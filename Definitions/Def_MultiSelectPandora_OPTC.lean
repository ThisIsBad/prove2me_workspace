import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_Inst_mean
import Definitions.Def_MultiSelectPandora_topSum

namespace MultiSelectPandora

/-- **`OPT_C`, the utility of selecting the `k` boxes of largest mean without inspecting any box.** Beyhaghi–Han–Luqman
manuscript, Lemma 3.8, p.9 (PDF p.10). -/
noncomputable def OPTC (I : Inst) (k : ℕ) : ℝ := topSum k (List.ofFn I.mean)

end MultiSelectPandora
