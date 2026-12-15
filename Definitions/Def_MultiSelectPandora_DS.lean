import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_delta

namespace MultiSelectPandora

/-- **The small-value rounding `D^S(v) = ⌊v/(θε²)⌋ · θε²`.** Beyhaghi–Han–Luqman manuscript, §3.3, p.14 (PDF p.15). -/
noncomputable def DS (I : Inst) (k : ℕ) (ε v : ℝ) : ℝ := (⌊v / delta I k ε⌋ : ℝ) * delta I k ε

end MultiSelectPandora
