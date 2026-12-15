import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_Inst_mean
import Definitions.Def_MultiSelectPandora_DS

namespace MultiSelectPandora

/-- **The constant `b_i = D^S(E[v_i])`.** Beyhaghi–Han–Luqman manuscript, §3.3, p.14 (PDF p.15). -/
noncomputable def bVal (I : Inst) (k : ℕ) (ε : ℝ) (i : Fin I.n) : ℝ := DS I k ε (I.mean i)

end MultiSelectPandora
