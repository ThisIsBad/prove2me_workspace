import Mathlib
import Definitions.Def_SpedalieriQHT_hoeffdingP

namespace SpedalieriQHT

/-- The quantum Hoeffding bound `H(r) = sup_{0 ≤ s < 1} P(r, s)`.

Spedalieri–Braunstein, arXiv:1407.0884v3, Sec. II B, Eq. (15), p.3:
"H(r) := sup_{0≤s<1} P(r, s)".

**Formalization Note.** The supremum is taken in the complete lattice `EReal` over
`s ∈ [0, 1)` (`Set.Ico 0 1`), so it is a genuine supremum and may be `+∞`. -/
noncomputable def qhb {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ0 ρ1 : H →L[ℂ] H) (r : ℝ) : EReal :=
  ⨆ s ∈ Set.Ico (0 : ℝ) 1, hoeffdingP ρ0 ρ1 r s

end SpedalieriQHT
