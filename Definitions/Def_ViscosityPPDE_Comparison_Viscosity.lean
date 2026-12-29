import Mathlib
import Definitions.Def_Peng1990_SMP_Stochastic
import Definitions.Def_ViscosityPPDE_Comparison_Calculus

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace ViscosityPPDE.Comparison

variable {d : ℕ} {T : ℝ≥0}

/-- `β ∈ 𝒰^L_t`: an `𝔽^t`-progressively measurable `ℝ^d`-valued process each of whose components
is bounded by `L`. -/
def IsUL (T t : ℝ≥0) (L : ℝ) (β : ℝ≥0 → Omega d T t → Rd d) : Prop :=
  IsStronglyProgressive (filt d T t) β ∧ ∀ s ω i, |β s ω i| ≤ L

/-- `J = (J^1, …, J^d)` are Itô integral processes `J^i_s = ∫_0^s β^i_r dB^{t,i}_r` under `P^t_0`
for the filtration `𝔽^t` (Peng's `IsItoIntegral`). Since `B^t` vanishes on `[0,t]`, `J^i_s` is the
paper's `∫_t^s β^i_r dB^{t,i}_r`. -/
def IsItoOf (P0 : Measure (Omega d T 0)) (t : ℝ≥0) (β : ℝ≥0 → Omega d T t → Rd d)
    (J : Fin d → ℝ≥0 → Omega d T t → ℝ) : Prop :=
  ∀ i, Peng1990.SMP.IsItoIntegral (filt d T t) (Pt P0 t) T (fun s ω => ω.1 s i)
    (fun s ω => β s ω i) (J i)

/-- The Girsanov density (3.4) `M^{t,β}_T = exp(∫_t^T β_r dB^t_r − ½ ∫_t^T |β_r|² dr)`, so that
`dP^{t,β} = M^{t,β}_T dP^t_0`. -/
noncomputable def density (T t : ℝ≥0) (β : ℝ≥0 → Omega d T t → Rd d)
    (J : Fin d → ℝ≥0 → Omega d T t → ℝ) (ω : Omega d T t) : ℝ :=
  Real.exp (∑ i, J i T ω - (1 / 2) * ∫ r in Set.Icc (t : ℝ) T, ‖β r.toNNReal ω‖ ^ 2)

/-- `ℰ̲^L_t[ξ] ≥ 0`, written without the infimum (3.5): for every `β ∈ 𝒰^L_t`,
`E^{P^{t,β}}[ξ] = E^{P^t_0}[M^{t,β}_T ξ]` is well defined and `≥ 0`. -/
def LowerExpNonneg (P0 : Measure (Omega d T 0)) (t : ℝ≥0) (L : ℝ) (ξ : Omega d T t → ℝ) : Prop :=
  ∀ β, IsUL T t L β → ∀ J, IsItoOf P0 t β J →
    Integrable (fun ω => density T t β J ω * ξ ω) (Pt P0 t) ∧
      0 ≤ ∫ ω, density T t β J ω * ξ ω ∂(Pt P0 t)

/-- `ℰ̄^L_t[ξ] ≤ 0`, written without the supremum (3.5): for every `β ∈ 𝒰^L_t`,
`E^{P^{t,β}}[ξ]` is well defined and `≤ 0`. -/
def UpperExpNonpos (P0 : Measure (Omega d T 0)) (t : ℝ≥0) (L : ℝ) (ξ : Omega d T t → ℝ) : Prop :=
  ∀ β, IsUL T t L β → ∀ J, IsItoOf P0 t β J →
    Integrable (fun ω => density T t β J ω * ξ ω) (Pt P0 t) ∧
      ∫ ω, density T t β J ω * ξ ω ∂(Pt P0 t) ≤ 0

/-- `(φ − u^{t,ω})_{τ̃ ∧ τ}` as a random variable on `Ω^t`, where `u^{t,ω}(s, ω') = u(s, ω ⊗_t ω')`. -/
def stoppedDiff (u : ℝ≥0 → Omega d T 0 → ℝ) (t : ℝ≥0) (ω : Omega d T 0)
    (φ : ℝ≥0 → Omega d T t → ℝ) (τ' τ : Omega d T t → ℝ≥0) (ω' : Omega d T t) : ℝ :=
  φ (min (τ' ω') (τ ω')) ω' - u (min (τ' ω') (τ ω')) (concat ω t ω')

/-- The condition defining `φ ∈ 𝒜̲^L u(t, ω)` in (3.6), for `φ ∈ C^{1,2}_b(Λ^t)`:
`0 = φ(t,0) − u(t,ω) = min_{τ̃ ∈ 𝒯^t} ℰ̲^L_t[(φ − u^{t,ω})_{τ̃∧τ}]` for some `τ ∈ 𝒯^t_+`.
The minimum is attained at `τ̃ ≡ t`, where the argument is `0`; so the condition says
`φ(t,0) = u(t,ω)` and `ℰ̲^L_t[(φ − u^{t,ω})_{τ̃∧τ}] ≥ 0` for every `τ̃ ∈ 𝒯^t`. -/
def InTestSub (P0 : Measure (Omega d T 0)) (L : ℝ) (u : ℝ≥0 → Omega d T 0 → ℝ) (t : ℝ≥0)
    (ω : Omega d T 0) (φ : ℝ≥0 → Omega d T t → ℝ) : Prop :=
  φ t (zeroPath d T t) = u t ω ∧ ∃ τ, IsStopTPlus T t τ ∧
    ∀ τ', IsStopT T t τ' → LowerExpNonneg P0 t L (stoppedDiff u t ω φ τ' τ)

/-- The condition defining `φ ∈ 𝒜̄^L u(t, ω)` in (3.6): `φ(t,0) = u(t,ω)` and
`ℰ̄^L_t[(φ − u^{t,ω})_{τ̃∧τ}] ≤ 0` for every `τ̃ ∈ 𝒯^t` (the maximum is attained at `τ̃ ≡ t`). -/
def InTestSuper (P0 : Measure (Omega d T 0)) (L : ℝ) (u : ℝ≥0 → Omega d T 0 → ℝ) (t : ℝ≥0)
    (ω : Omega d T 0) (φ : ℝ≥0 → Omega d T t → ℝ) : Prop :=
  φ t (zeroPath d T t) = u t ω ∧ ∃ τ, IsStopTPlus T t τ ∧
    ∀ τ', IsStopT T t τ' → UpperExpNonpos P0 t L (stoppedDiff u t ω φ τ' τ)

/-- The shifted operator of Definition 3.3,
`(ℒ^{t,ω}φ)(s, ω̃) = −∂_t φ − ½ tr ∂²_{ωω} φ − f^{t,ω}(s, ω̃, y, ∂_ω φ)` with `y = φ(s, ω̃)`, the
derivatives being those of the `C^{1,2}_b` data `X` at the time `s` and path `p`, and
`f^{t,ω}(s, ω̃, ·, ·) = f(s, ω ⊗_t ω̃, ·, ·)`. -/
noncomputable def shiftedOp (f : ℝ≥0 → Omega d T 0 → ℝ → Rd d → ℝ) (t : ℝ≥0) (ω : Omega d T 0)
    (X : C12Data d) (s : ℝ≥0) (p : ℝ≥0 → Rd d) (ω' : Omega d T t) (y : ℝ) : ℝ :=
  -X.dt s p - (1 / 2) * Matrix.trace (X.dww s p) - f s (concat ω t ω') y (X.dw s p)

/-- `u` is a viscosity `L`-subsolution of (3.1) (Definition 3.3(i)): `u ∈ C^0_b(Λ)` and for every
`(t, ω) ∈ [0,T) × Ω` and every `φ ∈ 𝒜̲^L u(t,ω)`, `(ℒ^{t,ω}φ)(t, 0) ≤ 0`, the derivatives at
`(t, 0)` being those of any `C^{1,2}_b(Λ̂^t)` extension of `φ`. -/
def IsViscSubL (P0 : Measure (Omega d T 0)) (f : ℝ≥0 → Omega d T 0 → ℝ → Rd d → ℝ) (L : ℝ)
    (u : ℝ≥0 → Omega d T 0 → ℝ) : Prop :=
  IsC0b T 0 u ∧ ∀ t ω, t < T → ∀ (φ : ℝ≥0 → Omega d T t → ℝ) (X : C12Data d),
    ExtC12b T t φ X → InTestSub P0 L u t ω φ →
      shiftedOp f t ω X t 0 (zeroPath d T t) (φ t (zeroPath d T t)) ≤ 0

/-- `u` is a viscosity `L`-supersolution of (3.1) (Definition 3.3(i)). -/
def IsViscSuperL (P0 : Measure (Omega d T 0)) (f : ℝ≥0 → Omega d T 0 → ℝ → Rd d → ℝ) (L : ℝ)
    (u : ℝ≥0 → Omega d T 0 → ℝ) : Prop :=
  IsC0b T 0 u ∧ ∀ t ω, t < T → ∀ (φ : ℝ≥0 → Omega d T t → ℝ) (X : C12Data d),
    ExtC12b T t φ X → InTestSuper P0 L u t ω φ →
      0 ≤ shiftedOp f t ω X t 0 (zeroPath d T t) (φ t (zeroPath d T t))

/-- Viscosity subsolution (Definition 3.3(ii)): a viscosity `L`-subsolution for some `L ≥ 0`,
the same `L` for all `(t, ω)`. -/
def IsViscSub (P0 : Measure (Omega d T 0)) (f : ℝ≥0 → Omega d T 0 → ℝ → Rd d → ℝ)
    (u : ℝ≥0 → Omega d T 0 → ℝ) : Prop :=
  ∃ L, 0 ≤ L ∧ IsViscSubL P0 f L u

/-- Viscosity supersolution (Definition 3.3(ii)). -/
def IsViscSuper (P0 : Measure (Omega d T 0)) (f : ℝ≥0 → Omega d T 0 → ℝ → Rd d → ℝ)
    (u : ℝ≥0 → Omega d T 0 → ℝ) : Prop :=
  ∃ L, 0 ≤ L ∧ IsViscSuperL P0 f L u

/-- Viscosity solution (Definition 3.3(iii)). -/
def IsViscSol (P0 : Measure (Omega d T 0)) (f : ℝ≥0 → Omega d T 0 → ℝ → Rd d → ℝ)
    (u : ℝ≥0 → Omega d T 0 → ℝ) : Prop :=
  IsViscSub P0 f u ∧ IsViscSuper P0 f u

end ViscosityPPDE.Comparison
