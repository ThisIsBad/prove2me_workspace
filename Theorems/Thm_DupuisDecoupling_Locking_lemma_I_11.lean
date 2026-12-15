import Mathlib
import Definitions.Def_DupuisDecoupling_Locking_Basic

open Matrix

set_option autoImplicit false

namespace DupuisDecoupling.Locking

/-- **Lemma I.11 (Existence of small nets)** (p. xviii), corrected: `0 < ε ⩽ 1` or `4 ⩽ ε ⩽ 5`.
For any Hilbert space `A` of dimension `|A|` there exists an `ε`-net `𝔑 ⊆ A` (Definition I.1) of
size `|𝔑| ⩽ (5/ε)^{2|A|}`. (False for `ε > 5`, and for `|A| = 1`, `5/√2 < ε < 4`; the rest of
`(1, 4)` is not settled.) -/
theorem lemma_I_11 {A : Type} [Fintype A] [DecidableEq A] (ε : ℝ)
    (hε : (0 < ε ∧ ε ≤ 1) ∨ (4 ≤ ε ∧ ε ≤ 5)) :
    ∃ 𝔑 : Finset (A → ℂ), IsEpsNet ε (𝔑 : Set (A → ℂ)) ∧
      (𝔑.card : ℝ) ≤ (5 / ε) ^ (2 * Fintype.card A) := by sorry

end DupuisDecoupling.Locking

