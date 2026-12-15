import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_Inst_Valid
import Definitions.Def_MultiSelectPandora_Inst_dp
import Definitions.Def_MultiSelectPandora_OPT
import Definitions.Def_MultiSelectPandora_ISL
import Definitions.Def_MultiSelectPandora_DPData_u
import Definitions.Def_MultiSelectPandora_DPPolicy

namespace MultiSelectPandora

/-- **Claim 3.30 (execution on the original instance)**, p.17 (PDF p.18); proof p.17 and Claim A.7, pp.35–36 (PDF pp.36–37). Beyhaghi–Han–Luqman manuscript.

**Formalization Note.** The same function of the history is executed on `I`. The positions are shared, so the statement is for every policy, not only those reading `w`, which is all `I^SL` can reveal. `⊤` is above every value (`topLevel`), which this claim needs. -/
theorem claim_3_30 (I : Inst) (hI : I.Valid) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) (hOPT : 0 < OPT I k)
    (π : DPPolicy I.n) : (ISL I k ε).u k π ≤ I.dp.u k π := by sorry

end MultiSelectPandora

