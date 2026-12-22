import Mathlib

namespace PersonalizedRM.RevenueGap

open MeasureTheory ProbabilityTheory

/-- The parameter `θ = (γ₁ᵀ, β₁, …, γ_Jᵀ, β_J)ᵀ` (p. 12): coordinate `(j, k)` is `γ_{jk}` for
`k < d` and `β_j` for `k = Fin.last d`. It lives in `EuclideanSpace`, so `‖θ‖` is the paper's
ℓ2 norm `‖θ‖₂`. -/
abbrev Param (J d : ℕ) := EuclideanSpace ℝ (Fin J × Fin (d + 1))

/-- The feature–price vector `x = (z, p_j) ∈ ℝ^{d+1}`; its last coordinate is the price. -/
def featPrice {d : ℕ} (z : Fin d → ℝ) (pj : ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc z pj

/-- The mean utility `V_j = ⟨γ_j, z⟩ + β_j p_j` of product `j` (p. 8). -/
def utility {J d : ℕ} (θ : Param J d) (z : Fin d → ℝ) (p : Fin J → ℝ) (j : Fin J) : ℝ :=
  ∑ k, θ (j, k) * featPrice z (p j) k

/-- The ℓ1 norm `‖θ‖₁ = Σ |θ_{jk}|` (p. 10). -/
def l1norm {J d : ℕ} (θ : Param J d) : ℝ :=
  ∑ jk, |θ jk|

/-- The MNL choice probabilities (1), p. 8. `none` is the no-purchase option `0`; a product
outside the offered assortment `S` is chosen with probability `0`. -/
noncomputable def choiceProb {J d : ℕ} (θ : Param J d) (z : Fin d → ℝ) (S : Finset (Fin J))
    (p : Fin J → ℝ) : Option (Fin J) → ℝ
  | none => 1 / (1 + ∑ l ∈ S, Real.exp (utility θ z p l))
  | some j =>
      if j ∈ S then Real.exp (utility θ z p j) / (1 + ∑ l ∈ S, Real.exp (utility θ z p l))
      else 0

/-- The expected revenue `f_z(S, p; θ) = Σ_{j∈S} p_j P_z(j; S, p, θ)` (p. 16). -/
noncomputable def revenue {J d : ℕ} (θ : Param J d) (z : Fin d → ℝ) (S : Finset (Fin J))
    (p : Fin J → ℝ) : ℝ :=
  ∑ j ∈ S, p j * choiceProb θ z S p (some j)

/-- The price box `P = [p_min, 1]^J` (p. 8, with `p_max = 1`). -/
def priceBox (J : ℕ) (pmin : ℝ) : Set (Fin J → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc pmin 1)

/-- `(S, p) ∈ argmax_{S'∈𝒮, p'∈P} f_z(S', p'; θ)` (p. 16): an optimal assortment and pricing
decision for the feature vector `z` under the parameter `θ`. -/
def IsOracleDecision {J d : ℕ} (𝒮 : Set (Finset (Fin J))) (pmin : ℝ) (θ : Param J d)
    (z : Fin d → ℝ) (S : Finset (Fin J)) (p : Fin J → ℝ) : Prop :=
  S ∈ 𝒮 ∧ p ∈ priceBox J pmin ∧
    ∀ S' ∈ 𝒮, ∀ p' ∈ priceBox J pmin, revenue θ z S' p' ≤ revenue θ z S p

/-- The negative log-likelihood `ℓ_n(θ) = −(1/n) Σ_i log P_{z_i}(y_i; S_i, p_i, θ)` (p. 10) of
the sample `T = {(z_i, S_i, p_i, y_i)}_{i=1}^n`. -/
noncomputable def negLogLik {n J d : ℕ} (S : Fin n → Finset (Fin J)) (z : Fin n → Fin d → ℝ)
    (p : Fin n → Fin J → ℝ) (y : Fin n → Option (Fin J)) (θ : Param J d) : ℝ :=
  -(1 / (n : ℝ)) * ∑ i, Real.log (choiceProb θ (z i) (S i) (p i) (y i))

/-- `θhat` is an ℓ1-constrained maximum likelihood estimate (p. 10): it minimizes `ℓ` over the
ℓ1 ball `‖θ‖₁ ≤ R`. -/
def IsConstrainedMLE {J d : ℕ} (R : ℝ) (ℓ : Param J d → ℝ) (θhat : Param J d) : Prop :=
  l1norm θhat ≤ R ∧ ∀ θ, l1norm θ ≤ R → ℓ θhat ≤ ℓ θ

/-- Inverse-CDF draw from the probabilities `q` on `S ∪ {none}`: the first `j ∈ S` (in the order
of `Fin J`) with `u < Σ_{l∈S, l≤j} q(some l)`, and `none` if there is no such `j`. When `u` is
uniform on `[0, 1]`, the draw equals `some j` with probability `q (some j)` for `j ∈ S`, and
`none` with probability `1 − Σ_{j∈S} q (some j)`. -/
noncomputable def mnlDraw {J : ℕ} (q : Option (Fin J) → ℝ) (S : Finset (Fin J)) (u : ℝ) :
    Option (Fin J) :=
  let T := S.filter (fun j => u < ∑ l ∈ S.filter (· ≤ j), q (some l))
  if h : T.Nonempty then some (T.min' h) else none

/-- The random vector `X` is sub-Gaussian with sub-Gaussian norm at most `ψ`, in the moment form of
EC.1 (p. ec1): for every `w` in the Euclidean unit ball and every `q ≥ 1`,
`(E|⟨X, w⟩|^q)^{1/q} ≤ ψ √q`. -/
def IsSubGaussianVec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (X : Ω → Fin m → ℝ) (ψ : ℝ) : Prop :=
  ∀ w : Fin m → ℝ, ∑ k, w k ^ 2 ≤ 1 → ∀ q : ℝ, 1 ≤ q →
    (∫ ω, |∑ k, w k * X ω k| ^ q ∂P) ^ (1 / q) ≤ ψ * Real.sqrt q

/-- `I_j = {i : j ∈ S_i}`, the transactions that offer product `j` (Assumption 2(a), p. 13). -/
def offered {n J : ℕ} (S : Fin n → Finset (Fin J)) (j : Fin J) : Finset (Fin n) :=
  Finset.univ.filter (fun i => j ∈ S i)

/-- Assumption 1 (p. 12) together with the standing data conventions of pp. 8–12.

The historical assortments `S i` are deterministic; the features `z i`, the prices `price i` and
the outcomes `y i` are random. Assumption 1(a) and well-specification (p. 12: the outcomes follow
the logit model at the true parameter `θstar`) are encoded by realizing every outcome as the
inverse-CDF draw `mnlDraw` of the MNL law at `θstar` from a uniform variable `u i`, the `u i`
being independent of each other and of all features and prices. Assumption 1(b): for each product
`j` the vectors `x_ij = (z_i, p_ij)` are independent across `i`, each sub-Gaussian with norm at
most `ψ`. -/
structure Assumption1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n J d : ℕ}
    (S : Fin n → Finset (Fin J)) (z : Fin n → Ω → Fin d → ℝ) (price : Fin n → Ω → Fin J → ℝ)
    (u : Fin n → Ω → ℝ) (y : Fin n → Ω → Option (Fin J)) (θstar : Param J d) (pmin ψ : ℝ) :
    Prop where
  /-- `p_min > 0` (p. 8) -/
  pmin_pos : 0 < pmin
  /-- `p_min ≤ p_max = 1` (p. 8) -/
  pmin_le_one : pmin ≤ 1
  measurable_z : ∀ i, Measurable (z i)
  measurable_price : ∀ i, Measurable (price i)
  measurable_u : ∀ i, Measurable (u i)
  /-- `‖z‖∞ ≤ 1` (p. 8) -/
  z_bdd : ∀ i ω k, |z i ω k| ≤ 1
  /-- `p_i ∈ P = [p_min, 1]^J` (p. 8) -/
  price_mem : ∀ i ω, price i ω ∈ priceBox J pmin
  /-- Assumption 1(b): for each `j`, the `x_ij` are independent across `i` -/
  indep_x : ∀ j, iIndepFun (fun i ω => featPrice (z i ω) (price i ω j)) P
  /-- Assumption 1(b): uniform sub-Gaussian norm `ψ` -/
  subGaussian : ∀ i j, IsSubGaussianVec P (fun ω => featPrice (z i ω) (price i ω j)) ψ
  u_uniform : ∀ i, P.map (u i) = volume.restrict (Set.Icc (0 : ℝ) 1)
  u_iIndep : iIndepFun u P
  u_indep_x : IndepFun (fun ω i => u i ω) (fun ω => (fun i => z i ω, fun i => price i ω)) P
  /-- Assumption 1(a) and well-specification: `y_i` is drawn from the MNL law (1) at `θstar` -/
  y_eq : ∀ i ω, y i ω = mnlDraw (choiceProb θstar (z i ω) (S i) (price i ω)) (S i) (u i ω)

/-- Assumption 2 (p. 13). (a) Every product is offered in at least `ν n` transactions, `ν > 0`.
(b) `λ_min(Σ_{I_j}) ≥ ρ > 0` for `Σ_{I_j} = (1/n_j) Σ_{i∈I_j} E(x_ij x_ijᵀ)`, written as the
quadratic-form bound `vᵀ Σ_{I_j} v ≥ ρ ‖v‖₂²`. -/
structure Assumption2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n J d : ℕ}
    (S : Fin n → Finset (Fin J)) (z : Fin n → Ω → Fin d → ℝ) (price : Fin n → Ω → Fin J → ℝ)
    (ν ρ : ℝ) : Prop where
  nu_pos : 0 < ν
  /-- Assumption 2(a): `n_j ≥ ν n` -/
  offered_ge : ∀ j, ν * n ≤ ((offered S j).card : ℝ)
  rho_pos : 0 < ρ
  /-- Assumption 2(b): `λ_min(Σ_{I_j}) ≥ ρ` -/
  min_eig : ∀ j (v : Fin (d + 1) → ℝ), ρ * ∑ k, v k ^ 2 ≤
    (1 / ((offered S j).card : ℝ)) * ∑ i ∈ offered S j,
      ∫ ω, (∑ k, v k * featPrice (z i ω) (price i ω j) k) ^ 2 ∂P

/-- `c = exp(−R) / [1 + exp(−R) + (J − 1) exp(R)]²` (p. ec4). -/
noncomputable def cMin (J : ℕ) (R : ℝ) : ℝ :=
  Real.exp (-R) / (1 + Real.exp (-R) + ((J : ℝ) - 1) * Real.exp R) ^ 2

/-- The strong convexity parameter `η = exp(−R) ν ρ / (2[1 + exp(−R) + (J − 1) exp(R)]²)` of (6),
p. 16, i.e. `η = ν ρ c / 2`. -/
noncomputable def etaSC (J : ℕ) (R ν ρ : ℝ) : ℝ :=
  ν * ρ * cMin J R / 2

end PersonalizedRM.RevenueGap
