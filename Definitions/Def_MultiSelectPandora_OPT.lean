import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_optState

namespace MultiSelectPandora

/-- **`OPT(I)`, as the Bellman value of `P(M, 0, k)`.** Beyhaghi–Han–Luqman manuscript, §2.2, p.6 (PDF p.7): "the original
problem is `P(M, 0, k̂)`", with `k̂ = k` for k-PNOI.

**Formalization Note.** Theorem 1.1 does not use this definition: it compares with every admissible policy directly. The
identification with the largest utility is part of `claim_3_1`. -/
noncomputable def OPT (I : Inst) (k : ℕ) : ℝ := optState I Finset.univ (0 : Fin k → ℝ) k

end MultiSelectPandora
