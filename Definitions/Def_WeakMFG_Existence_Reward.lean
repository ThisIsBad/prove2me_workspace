import Mathlib
import Definitions.Def_Peng1990_SMP_Stochastic
import Definitions.Def_WeakMFG_Existence_Model
import Definitions.Def_WeakMFG_Existence_Hyp

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Matrix

namespace WeakMFG.Existence

variable {d : ℕ} {T : ℝ≥0} {Ω : Type*} [MeasurableSpace Ω]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [MeasurableSpace EA] [BorelSpace EA]

/-- The Girsanov integrand `θ_s = σ⁻¹b(s, X, μ, α_s)` (p. 9). -/
noncomputable def theta {ψ : Path d T → ℝ}
    (σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ)) (Xp : Ω → Path d T)
    (μ : Ppsi ψ) (α : ℝ≥0 → Ω → EA) (s : ℝ≥0) (ω : Ω) : Fin d → ℝ :=
  (σ s (Xp ω))⁻¹ *ᵥ b s (Xp ω) μ (α s ω)

/-- `D` is a version of the density `dP^{μ,α}/dP = E(∫₀^· σ⁻¹b(t, X, μ, α_t) dW_t)_T` (p. 9):
`D = exp(∑_j J_j(T) − ½ ∫₀ᵀ |θ_s|² ds)` for Itô integrals `J_j = ∫ θ^j dW^j` (Euclidean `|·|²`
written as a coordinate sum).
Formalization Note (D6): Itô integrals are relations (`IsItoIntegral` says `J_j` is *a* version),
so a density is a predicate on versions; statements quantify over all versions. -/
def IsDensity {ψ : Path d T → ℝ} (B : Base d T Ω)
    (σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ)) (Xp : Ω → Path d T)
    (μ : Ppsi ψ) (α : ℝ≥0 → Ω → EA) (D : Ω → ℝ) : Prop :=
  ∃ J : Fin d → ℝ≥0 → Ω → ℝ,
    (∀ j, Peng1990.SMP.IsItoIntegral B.filt B.P T (fun s ω => B.W s ω j)
      (fun s ω => theta σ b Xp μ α s ω j) (J j)) ∧
    ∀ ω, D ω = Real.exp (∑ j, J j T ω -
      (1 / 2) * ∫ s in Set.Icc (0 : ℝ) T, ∑ j, (theta σ b Xp μ α s.toNNReal ω j) ^ 2)

/-- `P^{μ,α}` for a density version `D`: `dP^{μ,α} = D dP` (p. 9). -/
noncomputable def Pma (P : Measure Ω) (D : Ω → ℝ) : Measure Ω :=
  P.withDensity (fun ω => ENNReal.ofReal (D ω))

/-- The expected reward `J^{μ,q}(α) = E^{μ,α}[∫₀ᵀ f(t, X, μ, q_t, α_t) dt + g(X, μ)]` (p. 10),
computed as `E[D (∫₀ᵀ f dt + g)]` for a density version `D`. -/
noncomputable def Jrew {ψ : Path d T → ℝ} {A : Set EA} (B : Base d T Ω)
    (f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ) (g : Path d T → Ppsi ψ → ℝ)
    (Xp : Ω → Path d T) (μ : Ppsi ψ) (q : ℝ≥0 → PA A) (α : ℝ≥0 → Ω → EA) (D : Ω → ℝ) : ℝ :=
  ∫ ω, D ω * ((∫ t in Set.Icc (0 : ℝ) T,
      f t.toNNReal (Xp ω) μ (q t.toNNReal) (α t.toNNReal ω)) + g (Xp ω) μ) ∂B.P

/-- `V^{μ,q} = J^{μ,q}(α)` (p. 10): `α` is optimal, i.e. `J^{μ,q}(β) ≤ J^{μ,q}(α)` for every
admissible `β`, for all density versions of `α` and of `β`.
Formalization Note: `V^{μ,q} = sup_{α ∈ 𝔸} J^{μ,q}(α)` is never formed as a real supremum. -/
def IsOptimal {ψ : Path d T → ℝ} {A : Set EA} (B : Base d T Ω)
    (σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ))
    (f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ) (g : Path d T → Ppsi ψ → ℝ)
    (Xp : Ω → Path d T) (μ : Ppsi ψ) (q : ℝ≥0 → PA A) (α : ℝ≥0 → Ω → EA) : Prop :=
  ∀ β : ℝ≥0 → Ω → EA, IsAdmissible B A β →
    ∀ Dα Dβ : Ω → ℝ, IsDensity B σ b Xp μ α Dα → IsDensity B σ b Xp μ β Dβ →
      Jrew B f g Xp μ q β Dβ ≤ Jrew B f g Xp μ q α Dα

/-- Definition 3.4 (p. 10): `μ ∈ P_ψ(C)` and a measurable `q : [0, T] → P(A)` form a solution of
the MFG if there is `α ∈ 𝔸` with `V^{μ,q} = J^{μ,q}(α)`, `P^{μ,α} ∘ X⁻¹ = μ` and
`P^{μ,α} ∘ α_t⁻¹ = q_t` for almost every `t`.
Formalization Notes: (D6) a density version of `α` exists, and the two law identities hold for
every version; "almost every t" is Lebesgue-a.e. on `[0, T]`; `q` is measurable for the Borel
σ-field of the weak topology on `P(A)`; `P^{μ,α} ∘ α_t⁻¹` is a measure on `EA`, compared with
`q_t` pushed forward along `A ↪ EA`. -/
def IsMFGSolution {ψ : Path d T → ℝ} {A : Set EA} (B : Base d T Ω)
    (σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ))
    (f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ) (g : Path d T → Ppsi ψ → ℝ)
    (Xp : Ω → Path d T) (μ : Ppsi ψ) (q : ℝ≥0 → PA A) : Prop :=
  Measurable q ∧
  ∃ α : ℝ≥0 → Ω → EA, IsAdmissible B A α ∧
    (∃ D, IsDensity B σ b Xp μ α D) ∧
    IsOptimal B σ b f g Xp μ q α ∧
    ∀ D, IsDensity B σ b Xp μ α D →
      (Pma B.P D).map Xp = μ.toMeasure ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        (Pma B.P D).map (α t.toNNReal) = (q t.toNNReal).meas.map Subtype.val

/-- The Hamiltonian `h(t, x, μ, q, z, a) = f(t, x, μ, q, a) + z · σ⁻¹b(t, x, μ, a)` (3.2). -/
noncomputable def ham {ψ : Path d T → ℝ} {A : Set EA}
    (σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ))
    (f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ)
    (t : ℝ≥0) (x : Path d T) (μ : Ppsi ψ) (q : PA A) (z : Fin d → ℝ) (a : EA) : ℝ :=
  f t x μ q a + z ⬝ᵥ ((σ t x)⁻¹ *ᵥ b t x μ a)

/-- The maximized Hamiltonian `H(t, x, μ, q, z) = sup_{a ∈ A} h(t, x, μ, q, z, a)` (3.2).
Formalization Note: a real `sSup`; every statement using it assumes (S.1) and (S.3), under which
it is a maximum of a continuous function over the compact set `A`. -/
noncomputable def Ham {ψ : Path d T → ℝ} {A : Set EA}
    (σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ))
    (f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ)
    (t : ℝ≥0) (x : Path d T) (μ : Ppsi ψ) (q : PA A) (z : Fin d → ℝ) : ℝ :=
  sSup ((ham σ b f t x μ q z) '' A)

/-- The maximizer set `A(t, x, μ, q, z) = {a ∈ A : h(t, x, μ, q, z, a) = H(t, x, μ, q, z)}`
(3.2). By (S.5) it does not depend on `q`; the argument is kept. -/
def Amax {ψ : Path d T → ℝ} {A : Set EA}
    (σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ))
    (f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ)
    (t : ℝ≥0) (x : Path d T) (μ : Ppsi ψ) (q : PA A) (z : Fin d → ℝ) : Set EA :=
  {a ∈ A | ham σ b f t x μ q z a = Ham σ b f t x μ q z}

/-- Assumption (C) (p. 10): for each `(t, x, μ, z)` the set `A(t, x, μ, z)` is convex.
Formalization Note: required at every `(t, x)` where `σ(t, x)` is nonsingular, i.e. wherever the
page's `σ⁻¹` (and so `h` and `A(t, x, μ, z)`) is defined; it is quantified over every `q`. -/
def CondC {ψ : Path d T → ℝ} {A : Set EA}
    (σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ))
    (f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ) : Prop :=
  ∀ t x, IsUnit (σ t x).det → ∀ μ q z, Convex ℝ (Amax σ b f t x μ q z)

end WeakMFG.Existence
