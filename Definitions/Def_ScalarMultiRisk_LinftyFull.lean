import Mathlib
import Definitions.Def_ScalarMultiRisk_Linfty

open MeasureTheory

namespace ScalarMultiRisk

/-- **`L∞_t(ℝⁿ)`.** arXiv:1807.10694v5, §2, p.5: `L∞_t(E)`, i.e. `L∞_t(D)` with `D` the whole
space. `L∞(E)` of the paper is `LinftyFull B (Fin.last T)` (`L^p(D) := L^p_T(D)`, p.5). -/
def LinftyFull {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {E : Type*} [NormedAddCommGroup E]
    (B : FilteredSpace Ω T) (t : Fin (T + 1)) : Set (Ω → E) :=
  Linfty B t fun _ => Set.univ

end ScalarMultiRisk
