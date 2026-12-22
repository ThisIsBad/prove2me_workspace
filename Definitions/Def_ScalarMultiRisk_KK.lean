import Mathlib
import Definitions.Def_ScalarMultiRisk_Market
import Definitions.Def_ScalarMultiRisk_Linfty

open MeasureTheory

namespace ScalarMultiRisk

/-- **The set `𝕂_t`.** arXiv:1807.10694v5, Definition 3.1, p.7: `𝕂_t = ∑_{s=t}^T L∞_s(K_s)`, the
Minkowski sum of the `F_s`-measurable bounded selections of the `K_s`.

**Formalization Note.** The Minkowski sum is taken on a.e.-classes. -/
def KK {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} (A : Market Ω T d) (t : Fin (T + 1)) :
    Set (Ω → Fin d → ℝ) :=
  {k | ∃ f : Fin (T + 1) → Ω → Fin d → ℝ,
    (∀ s, t ≤ s → f s ∈ Linfty A.toFilteredSpace s fun ω => (A.K s ω : Set (Fin d → ℝ))) ∧
      k =ᵐ[A.P] ∑ s ∈ Finset.Ici t, f s}

end ScalarMultiRisk
