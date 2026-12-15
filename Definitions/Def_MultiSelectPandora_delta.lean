import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_theta

namespace MultiSelectPandora

/-- **The small grid width `δ = θ ε²`.** Beyhaghi–Han–Luqman manuscript, §3.3, p.14 (PDF p.15), and p.33 (PDF p.34). -/
noncomputable def delta (I : Inst) (k : ℕ) (ε : ℝ) : ℝ := theta I k ε * ε ^ 2

end MultiSelectPandora
