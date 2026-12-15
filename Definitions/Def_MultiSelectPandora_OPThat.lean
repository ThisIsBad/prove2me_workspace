import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_W
import Definitions.Def_MultiSelectPandora_OPTC

namespace MultiSelectPandora

/-- **The estimate `OPT^ = W(M, 0) + OPT_C`.** Beyhaghi–Han–Luqman manuscript, p.9 (PDF p.10). -/
noncomputable def OPThat (I : Inst) (k : ℕ) : ℝ := W I Finset.univ (0 : Fin k → ℝ) + OPTC I k

end MultiSelectPandora
