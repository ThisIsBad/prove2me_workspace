import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_Inst_mean
import Definitions.Def_MultiSelectPandora_DPData

namespace MultiSelectPandora

/-- **The dynamic program of Table 1 for an instance `I`.** Beyhaghi–Han–Luqman manuscript, Table 1, p.7 (PDF p.8). -/
noncomputable def Inst.dp (I : Inst) : DPData I.n I.s := ⟨I.c, I.prob, I.val, I.val, I.mean⟩

end MultiSelectPandora
