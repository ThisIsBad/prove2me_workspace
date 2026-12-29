import Mathlib
import Definitions.Def_AddictivePlatforms_Compete_Model

open Set Filter Topology
open scoped ENNReal

namespace AddictivePlatforms.Costly

/-! # The attention-competition game with costly addictiveness

Ichihashi & Kim, *Addictive Platforms*, Bank of Canada Staff Working Paper 2022-16 (Apr. 1, 2022):
§2 (pp. 4–7), (3) (p. 11), Definition 1 (p. 14), §5 and Assumption 3 (p. 16), Appendix D (pp. 33–37).

Conventions.
* `K` platforms are `Fin K`; the paper's "platform 1" is the index `0`.
* `u a d` is the paper's `u(a, d)` (attention first, addictiveness second); in this section
  `u(a, d) = v(a − d)` (Assumption 3), written `uOf v`. `C` is the attention cost, `γ` the cost of
  addictiveness and `κ` its scale. Only values on `ℝ₊` (resp. `ℝ₊²`) matter for `u`, `C`, `γ`.
* The attention cap `Ā ∈ ℝ₊ ∪ {∞}` is `Abar : ℝ≥0∞`; real totals are compared with it through
  `ENNReal.ofReal`.
* Derivatives on `ℝ₊` are one-sided: `derivWithin … (Ici 0)`. `v` is defined on all of `ℝ`
  (`a − d` can be negative) and its derivative is the two-sided `deriv v`.
-/

/-- The second derivative `C″(a)`, one-sided on `ℝ₊`. -/
noncomputable def Cderiv2 (C : ℝ → ℝ) (a : ℝ) : ℝ :=
  derivWithin (AddictivePlatforms.Compete.Cderiv C) (Ici 0) a

/-- The utility of Assumption 3 (p. 16): `u(a, d) = v(a − d)`. -/
def uOf (v : ℝ → ℝ) : ℝ → ℝ → ℝ := fun a d => v (a - d)

/-- **Assumption 3** (p. 16), apart from `κ > 0` (which the statements carry as a hypothesis on the
cost scale `κ`) and `u(a, d) = v(a − d)` (which the statements impose by using `uOf v`).
`γ : ℝ₊ → ℝ₊` is increasing (weakly), strictly convex and differentiable, with
`lim_{d→0} γ′(d) = 0` and `lim_{d→∞} γ′(d) = ∞`; `g` is the inverse of `v′`, and
`g′(C′(x)) C″(x)` is weakly decreasing in `x ≥ 0`.

Pin (disclosed): "`g` is the inverse of `v′`" is encoded as `g (v′ x) = x` for every `x` and
`v′ (g (C′ x)) = C′ x` for every `x ≥ 0` (so `g` is defined at the values `C′(x)` it is applied to),
and `g` is differentiable at each `C′(x)`, `x ≥ 0` (so that `g′(C′(x))` is meaningful). -/
structure Assumption3 (v : ℝ → ℝ) (C : ℝ → ℝ) (γ : ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  /-- `γ : ℝ₊ → ℝ₊`. -/
  γ_nonneg : ∀ d : ℝ, 0 ≤ d → 0 ≤ γ d
  /-- `γ` is increasing (weakly). -/
  γ_monotoneOn : MonotoneOn γ (Ici 0)
  γ_strictConvexOn : StrictConvexOn ℝ (Ici 0) γ
  γ_differentiableOn : DifferentiableOn ℝ γ (Ici 0)
  /-- `lim_{d → 0⁺} γ′(d) = 0`. -/
  γ_deriv_zero : Tendsto (derivWithin γ (Ici 0)) (𝓝[>] 0) (𝓝 0)
  /-- `lim_{d → ∞} γ′(d) = ∞`. -/
  γ_deriv_atTop : Tendsto (derivWithin γ (Ici 0)) atTop atTop
  /-- `g` is a left inverse of `v′`. -/
  g_leftInv : ∀ x : ℝ, g (deriv v x) = x
  /-- `g` inverts `v′` at every value `C′(x)`, `x ≥ 0`. -/
  g_rightInv : ∀ x : ℝ, 0 ≤ x → deriv v (g (AddictivePlatforms.Compete.Cderiv C x)) = AddictivePlatforms.Compete.Cderiv C x
  /-- `g` is differentiable at every `C′(x)`, `x ≥ 0`. -/
  g_differentiableAt : ∀ x : ℝ, 0 ≤ x → DifferentiableAt ℝ g (AddictivePlatforms.Compete.Cderiv C x)
  /-- `g′(C′(x)) C″(x)` is weakly decreasing in `x ≥ 0`. -/
  antitoneOn : AntitoneOn (fun x => deriv g (AddictivePlatforms.Compete.Cderiv C x) * Cderiv2 C x) (Ici 0)

/-- The standing hypotheses of §5 for `K` platforms: Assumptions 1 and 2 for `u = uOf v`,
Assumption 3, and three disclosed pins: `u(·, d)` is *strictly* concave on `ℝ₊` for every `d ≥ 0`,
`C(0) = 0`, and the consumer's unconstrained problem has an optimum (`UncOptExists`). -/
structure Standing (v : ℝ → ℝ) (C : ℝ → ℝ) (γ : ℝ → ℝ) (g : ℝ → ℝ) (K : ℕ) : Prop where
  assumption1 : AddictivePlatforms.Compete.Assumption1 (uOf v) C
  assumption2 : AddictivePlatforms.Compete.Assumption2 (uOf v) C
  assumption3 : Assumption3 v C γ g
  /-- Pin: strict concavity of `u(·, d)` on `ℝ₊` for every `d ≥ 0`. -/
  strictConcaveOn_a : ∀ d : ℝ, 0 ≤ d → StrictConcaveOn ℝ (Ici 0) (fun a => uOf v a d)
  /-- Pin: `C(0) = 0`. -/
  C_zero : C 0 = 0
  /-- Pin: existence of the consumer's unconstrained optimum (p. 6). -/
  uncOptExists : AddictivePlatforms.Compete.UncOptExists (uOf v) C K

/-- Platform `k`'s payoff in §5 (p. 33, with `r = 1`): `a_k − κ γ(d_k)`, where the attention `a_k`
counts only if the consumer joins `k`. Pin (disclosed): the cost `κ γ(d_k)` is incurred whether
or not the consumer joins `k`. -/
noncomputable def platformPayoff {K : ℕ} (γ : ℝ → ℝ) (κ : ℝ) (d : Fin K → ℝ) (k : Fin K)
    (x : AddictivePlatforms.Compete.Choice K) : ℝ :=
  (if k ∈ x.1 then x.2 k else 0) - κ * γ (d k)

/-- Pure-strategy subgame perfect equilibrium (p. 7) of the game with cost `κ γ(d)`, with platform
profile `d` and consumer strategy `σ`: every `d_k ≥ 0`; the consumer solves (2) at **every** profile
of nonnegative addictiveness (on and off the path); and no platform `k` has a profitable unilateral
deviation to any `x ≥ 0`. -/
def IsSPE {K : ℕ} (u : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (γ : ℝ → ℝ) (κ : ℝ) (Abar : ℝ≥0∞)
    (d : Fin K → ℝ) (σ : AddictivePlatforms.Compete.ConsumerStrategy K) : Prop :=
  (∀ k, 0 ≤ d k) ∧
    (∀ d' : Fin K → ℝ, (∀ k, 0 ≤ d' k) → AddictivePlatforms.Compete.ConsumerOpt u C Abar d' (σ d')) ∧
    ∀ (k : Fin K) (x : ℝ), 0 ≤ x →
      platformPayoff γ κ (Function.update d k x) k (σ (Function.update d k x)) ≤
        platformPayoff γ κ d k (σ d)

/-- A choice in the consumer's restricted problem of Definition 1 (p. 14): she joins all platforms
or none, with a feasible attention profile. -/
def RestrictedFeasible {K : ℕ} (Abar : ℝ≥0∞) (x : AddictivePlatforms.Compete.Choice K) : Prop :=
  AddictivePlatforms.Compete.Feasible Abar x ∧ (x.1 = ∅ ∨ x.1 = Finset.univ)

/-- The choice `x` solves the consumer's restricted problem of Definition 1 at the profile `d`:
the best choice among "join all platforms" (with any feasible attention profile) and "join none". -/
def RestrictedOpt {K : ℕ} (u : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (Abar : ℝ≥0∞) (d : Fin K → ℝ)
    (x : AddictivePlatforms.Compete.Choice K) : Prop :=
  RestrictedFeasible Abar x ∧
    ∀ y : AddictivePlatforms.Compete.Choice K, RestrictedFeasible Abar y → AddictivePlatforms.Compete.payoff u C d y ≤ AddictivePlatforms.Compete.payoff u C d x

/-- The platforms' joint profit at the profile `d` when the consumer chooses `x`. -/
noncomputable def jointProfit {K : ℕ} (γ : ℝ → ℝ) (κ : ℝ) (d : Fin K → ℝ) (x : AddictivePlatforms.Compete.Choice K) : ℝ :=
  ∑ k, platformPayoff γ κ d k x

/-- **Definition 1** (p. 14), the joint-profit maximizing outcome `(d, σ)`: every `d_k ≥ 0`; at every
profile of nonnegative addictiveness the consumer solves the restricted problem (join all or none);
`d` maximizes the sum of the platforms' profits over all profiles of nonnegative addictiveness;
and the platforms break ties for the consumer: every maximizer gives the consumer at most her
payoff at `d`. -/
def IsJPM {K : ℕ} (u : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (γ : ℝ → ℝ) (κ : ℝ) (Abar : ℝ≥0∞)
    (d : Fin K → ℝ) (σ : AddictivePlatforms.Compete.ConsumerStrategy K) : Prop :=
  (∀ k, 0 ≤ d k) ∧
    (∀ d' : Fin K → ℝ, (∀ k, 0 ≤ d' k) → RestrictedOpt u C Abar d' (σ d')) ∧
    (∀ d' : Fin K → ℝ, (∀ k, 0 ≤ d' k) →
      jointProfit γ κ d' (σ d') ≤ jointProfit γ κ d (σ d)) ∧
    ∀ d' : Fin K → ℝ, (∀ k, 0 ≤ d' k) →
      jointProfit γ κ d' (σ d') = jointProfit γ κ d (σ d) →
      AddictivePlatforms.Compete.consumerSurplus u C d' σ ≤ AddictivePlatforms.Compete.consumerSurplus u C d σ

/-- `min{A, Ā}` as a real number, for `A ≥ 0` and `Ā ∈ ℝ₊ ∪ {∞}` (equal to `A` when `Ā = ∞`). -/
noncomputable def capMin (Abar : ℝ≥0∞) (A : ℝ) : ℝ :=
  (min (ENNReal.ofReal A) Abar).toReal

/-- `AD` is the function `A(·)` of Lemma D.1 (p. 34): for every `D ≥ 0`, `A(D) ≥ 0` solves
`A(D) − D = K g(C′(A(D)))`. -/
def IsAD (C : ℝ → ℝ) (g : ℝ → ℝ) (K : ℕ) (AD : ℝ → ℝ) : Prop :=
  ∀ D : ℝ, 0 ≤ D → 0 ≤ AD D ∧ AD D - D = (K : ℝ) * g (AddictivePlatforms.Compete.Cderiv C (AD D))

/-- The attention profile (A.6) (p. 34) on `K` joined platforms with addictiveness `d`:
`a_k = (1/K) [min{A(D), Ā} − D] + d_k`, where `D = ∑_k d_k`. -/
noncomputable def allocA6 {K : ℕ} (AD : ℝ → ℝ) (Abar : ℝ≥0∞) (d : Fin K → ℝ) (k : Fin K) : ℝ :=
  (1 / (K : ℝ)) * (capMin Abar (AD (∑ j, d j)) - ∑ j, d j) + d k

/-- The attention profile `a` is optimal for the consumer who has joined all `K` platforms with
addictiveness `d` (p. 34): it is feasible (`a ≥ 0`, `∑ a_k ≤ Ā`) and maximizes
`∑_k u(a_k, d_k) − C(∑_k a_k)` among feasible profiles. -/
def IsAllocOpt {K : ℕ} (u : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (Abar : ℝ≥0∞) (d : Fin K → ℝ)
    (a : Fin K → ℝ) : Prop :=
  AddictivePlatforms.Compete.Feasible Abar ((Finset.univ, a) : AddictivePlatforms.Compete.Choice K) ∧
    ∀ a' : Fin K → ℝ, AddictivePlatforms.Compete.Feasible Abar ((Finset.univ, a') : AddictivePlatforms.Compete.Choice K) →
      AddictivePlatforms.Compete.payoff u C d ((Finset.univ, a') : AddictivePlatforms.Compete.Choice K) ≤ AddictivePlatforms.Compete.payoff u C d ((Finset.univ, a) : AddictivePlatforms.Compete.Choice K)

/-- The function `Π(x, d)` of (A.10) (p. 35):
`(1/K) [min{A(x + (K − 1)d), Ā} − x − (K − 1)d] + x − κ γ(x)`. -/
noncomputable def PiA10 (AD : ℝ → ℝ) (γ : ℝ → ℝ) (κ : ℝ) (Abar : ℝ≥0∞) (K : ℕ) (x d : ℝ) : ℝ :=
  (1 / (K : ℝ)) * (capMin Abar (AD (x + ((K : ℝ) - 1) * d)) - x - ((K : ℝ) - 1) * d) + x -
    κ * γ x

/-- `d¹` satisfies (A.9) (p. 35): `d¹ ≥ 0` and `d¹ ∈ argmax_{x ≥ 0} Π(x, d¹)`. -/
def IsD1 (AD : ℝ → ℝ) (γ : ℝ → ℝ) (κ : ℝ) (Abar : ℝ≥0∞) (K : ℕ) (d1 : ℝ) : Prop :=
  0 ≤ d1 ∧ ∀ x : ℝ, 0 ≤ x → PiA10 AD γ κ Abar K x d1 ≤ PiA10 AD γ κ Abar K d1 d1

/-- `d¹_J` solves (A.11) (p. 36): `d¹_J ≥ 0` maximizes `min{A(K d), Ā} − K κ γ(d)` over `d ≥ 0`. -/
def IsD1J (AD : ℝ → ℝ) (γ : ℝ → ℝ) (κ : ℝ) (Abar : ℝ≥0∞) (K : ℕ) (d1J : ℝ) : Prop :=
  0 ≤ d1J ∧ ∀ d : ℝ, 0 ≤ d →
    capMin Abar (AD ((K : ℝ) * d)) - (K : ℝ) * κ * γ d ≤
      capMin Abar (AD ((K : ℝ) * d1J)) - (K : ℝ) * κ * γ d1J

/-- `d²_J` (p. 36): `d²_J ≥ 0`, and the consumer's best payoff from joining all `K` platforms, all of
addictiveness `d²_J`, is attained and equals `0`. -/
def IsD2J (u : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (Abar : ℝ≥0∞) (K : ℕ) (d2J : ℝ) : Prop :=
  0 ≤ d2J ∧
    (∃ a : Fin K → ℝ, AddictivePlatforms.Compete.Feasible Abar ((Finset.univ, a) : AddictivePlatforms.Compete.Choice K) ∧
      AddictivePlatforms.Compete.payoff u C (fun _ => d2J) ((Finset.univ, a) : AddictivePlatforms.Compete.Choice K) = 0) ∧
    ∀ a : Fin K → ℝ, AddictivePlatforms.Compete.Feasible Abar ((Finset.univ, a) : AddictivePlatforms.Compete.Choice K) →
      AddictivePlatforms.Compete.payoff u C (fun _ => d2J) ((Finset.univ, a) : AddictivePlatforms.Compete.Choice K) ≤ 0

end AddictivePlatforms.Costly
