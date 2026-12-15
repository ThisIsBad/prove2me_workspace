import Mathlib
import Definitions.Def_HayashiHoeffding_elog

open HayashiHoeffding (elog)

namespace SpedalieriQHT

/-- The fidelity bound `H_F(r) = sup_{0 ≤ s < 1} (−r s − ln F)/(1 − s)`.

Spedalieri–Braunstein, arXiv:1407.0884v3, Sec. III, Eq. (18), p.3:
"H_F(r) := sup_{0≤s<1} (−r s − ln F)/(1 − s)".

**Formalization Note.** This is the supremum of (18), not its closed form (19), which is a
theorem (`SpedalieriQHT.eq_19`). Values in `EReal`; `ln F` is the published extended logarithm `HayashiHoeffding.elog F`,
so `F = 0` gives `+∞` termwise. The parameter `F` is any real number; the theorems apply it to
a fidelity. -/
noncomputable def fidelityBound (F r : ℝ) : EReal :=
  ⨆ s ∈ Set.Ico (0 : ℝ) 1, (((-(r * s) : ℝ) : EReal) - elog F) / ((1 - s : ℝ) : EReal)

end SpedalieriQHT
