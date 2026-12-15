import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_resv

namespace MultiSelectPandora

/-- **The capped value `κ_i = min{v_i, σ_i}`**, at a support position. Beyhaghi–Han–Luqman manuscript, §2.3, p.6 (PDF p.7). -/
noncomputable def capped (I : Inst) (i : Fin I.n) (j : Fin (I.s i)) : ℝ := min (I.val i j) (resv I i)

end MultiSelectPandora
