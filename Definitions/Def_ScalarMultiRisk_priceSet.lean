import Mathlib
import Definitions.Def_ScalarMultiRisk_pointwiseDual
import Definitions.Def_ScalarMultiRisk_normKK
import Definitions.Def_ScalarMultiRisk_Linfty

open MeasureTheory

namespace ScalarMultiRisk

/-- **The set `𝒮` of eligible pricing processes.** arXiv:1807.10694v5, (4.3), p.18:
`𝒮 := {S ∈ ∏_{t=0}^T L∞_t(K_t⁺) | ∀ t = 0, …, T, ∀ i ∈ {2, …, d} : S_{t,1} = 1,
‖S_{t,i}‖_∞ ≤ max{‖e_i‖_{𝕂_T,0}, 1}}`.

**Formalization Note.** `S_{t,1} = 1` holds a.s., and the essential-supremum bound is the same
as the a.s. bound. Asset 1 is index `0`; `i ∈ {2, …, d}` is `i ≠ 0`. -/
def priceSet {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} [NeZero d] (A : Market Ω T d) :
    Set (Fin (T + 1) → Ω → Fin d → ℝ) :=
  {S | ∀ t, S t ∈ Linfty A.toFilteredSpace t (pointwiseDual A t) ∧
    (∀ᵐ ω ∂A.P, S t ω 0 = 1) ∧
    ∀ i : Fin d, i ≠ 0 → ∀ᵐ ω ∂A.P, |S t ω i| ≤ max (normKK A i) 1}

end ScalarMultiRisk
