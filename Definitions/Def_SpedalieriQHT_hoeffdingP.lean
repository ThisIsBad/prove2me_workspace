import Mathlib
import Definitions.Def_HayashiHoeffding_elog
import Definitions.Def_SpedalieriQHT_sOverlap

open HayashiHoeffding (elog)

namespace SpedalieriQHT

/-- The Hoeffding function `P(r, s) = (−r s − ln C_s)/(1 − s)`.

Spedalieri–Braunstein, arXiv:1407.0884v3, Sec. II B, Eq. (15), p.3:
"P(r, s) := (−r s − ln C_s)/(1 − s)", with `C_s` the s-overlap (16).

**Formalization Note.** Values in `EReal`, with `ln` the published extended logarithm `HayashiHoeffding.elog`
(`ln 0 = −∞`), so `P(r, s) = +∞` when `C_s = 0`. The term `−r s` is a finite real, so no
`⊤ − ⊤` arises. The division is by the real `1 − s`, positive on the range `0 ≤ s < 1` of (15). -/
noncomputable def hoeffdingP {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ0 ρ1 : H →L[ℂ] H) (r s : ℝ) : EReal :=
  (((-(r * s) : ℝ) : EReal) - elog (sOverlap ρ0 ρ1 s)) / ((1 - s : ℝ) : EReal)

end SpedalieriQHT
