import Mathlib
import Definitions.Def_HayashiHoeffding_elog
import Definitions.Def_SpedalieriQHT_pureState
import Definitions.Def_SpedalieriQHT_pureFidelity
import Definitions.Def_SpedalieriQHT_hoeffdingP
import Definitions.Def_SpedalieriQHT_qhb

open HayashiHoeffding (elog)

namespace SpedalieriQHT

/-- **Footnote [20].** For unit vectors `ψ0, ψ1`, every real `r`, `ρ0 = |ψ0⟩⟨ψ0|`,
`ρ1 = |ψ1⟩⟨ψ1|` and `F = F(|ψ0⟩, |ψ1⟩)`:
1. `H(r) = max{P(r, 0), sup_{0<s<1} P(r, s)}`;
2. `P(r, 0) = −ln C_0 = 0`;
3. this term can be neglected: `H(r) = sup_{0<s<1} P(r, s)`;
4. `sup_{0<s<1} P(r, s) = sup_{0<s<1} (−r s − ln F)/(1 − s)`, and this equals `ln(1/F)` for
   `r ≥ ln(1/F)` and `+∞` for `r < ln(1/F)`.

Spedalieri–Braunstein, arXiv:1407.0884v3, footnote [20], p.8: "We can write
H(r) = max{P(r, 0), sup_{0<s<1} P(r, s)}, where P(r, 0) = −ln C0 = 0 can be neglected and
sup_{0<s<1} P(r, s) = sup_{0<s<1} (−r s − ln F)/(1 − s) = ln 1/F for r ≥ ln 1/F, +∞ for
r < ln 1/F."

**Formalization Note.** Values in `EReal`; `ln(1/F)` is `-elog F` (`+∞` at `F = 0`). Clause 2
rests on `ρ^0 = 1` (`CFC.rpow`), so `C_0 = Tr ρ1 = 1`. -/
theorem footnote_20 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ0 ψ1 : H) (hψ0 : ‖ψ0‖ = 1) (hψ1 : ‖ψ1‖ = 1) (r : ℝ) :
    qhb (pureState ψ0) (pureState ψ1) r =
        max (hoeffdingP (pureState ψ0) (pureState ψ1) r 0)
          (⨆ s ∈ Set.Ioo (0 : ℝ) 1, hoeffdingP (pureState ψ0) (pureState ψ1) r s) ∧
      hoeffdingP (pureState ψ0) (pureState ψ1) r 0 = 0 ∧
      qhb (pureState ψ0) (pureState ψ1) r =
        ⨆ s ∈ Set.Ioo (0 : ℝ) 1, hoeffdingP (pureState ψ0) (pureState ψ1) r s ∧
      (⨆ s ∈ Set.Ioo (0 : ℝ) 1, hoeffdingP (pureState ψ0) (pureState ψ1) r s) =
        (⨆ s ∈ Set.Ioo (0 : ℝ) 1, (((-(r * s) : ℝ) : EReal) -
          elog (pureFidelity ψ0 (pureState ψ1))) / ((1 - s : ℝ) : EReal)) ∧
      (⨆ s ∈ Set.Ioo (0 : ℝ) 1, (((-(r * s) : ℝ) : EReal) -
          elog (pureFidelity ψ0 (pureState ψ1))) / ((1 - s : ℝ) : EReal)) =
        if -elog (pureFidelity ψ0 (pureState ψ1)) ≤ (r : EReal)
        then -elog (pureFidelity ψ0 (pureState ψ1)) else ⊤ := by sorry

end SpedalieriQHT

