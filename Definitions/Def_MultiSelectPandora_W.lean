import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_optState

namespace MultiSelectPandora

/-- **`W(U, α)`, the optimal expected utility of `P(U, α, 0)`.** Beyhaghi–Han–Luqman manuscript, §2.3, p.6 (PDF p.7):
Pandora's box with `k` selections and obligatory inspection, from the outside options `α`. -/
noncomputable def W (I : Inst) {k : ℕ} (U : Finset (Fin I.n)) (α : Fin k → ℝ) : ℝ := optState I U α 0

end MultiSelectPandora
