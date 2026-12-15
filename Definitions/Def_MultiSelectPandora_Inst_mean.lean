import Mathlib
import Definitions.Def_MultiSelectPandora_Inst

namespace MultiSelectPandora

/-- **The mean `E[v_i]`.** Beyhaghi–Han–Luqman manuscript, §2.1, p.5 (PDF p.6). -/
noncomputable def Inst.mean (I : Inst) (i : Fin I.n) : ℝ := ∑ j, I.prob i j * I.val i j

end MultiSelectPandora
