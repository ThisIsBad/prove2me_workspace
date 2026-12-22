import Mathlib
import Definitions.Def_ScalarMultiRisk_Market
import Definitions.Def_ScalarMultiRisk_Linfty

open MeasureTheory Matrix

namespace ScalarMultiRisk

/-- **The dual cone `𝕂_T⁺`.** arXiv:1807.10694v5, §2, p.6:
`C⁺ = {v ∈ L¹_t(ℝ^d) | 𝔼[vᵀu] ≥ 0 ∀ u ∈ C}`, for `C = 𝕂_T = L∞_T(K_T)`.

**Formalization Note.** The expectation is a Bochner integral, and `v` is integrable by
definition, while `u` is bounded, so `vᵀu` is integrable. -/
def dualKK {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} (A : Market Ω T d) :
    Set (Ω → Fin d → ℝ) :=
  {v | Integrable v A.P ∧
    ∀ u ∈ Linfty A.toFilteredSpace (Fin.last T)
      (fun ω => (A.K (Fin.last T) ω : Set (Fin d → ℝ))),
      0 ≤ ∫ ω, v ω ⬝ᵥ u ω ∂A.P}

end ScalarMultiRisk
