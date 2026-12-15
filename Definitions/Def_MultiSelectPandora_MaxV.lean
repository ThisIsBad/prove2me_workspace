import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_resv
import Definitions.Def_MultiSelectPandora_theta

namespace MultiSelectPandora

/-- **`MaxV := max{θ, max_i σ_i}`.** Beyhaghi–Han–Luqman manuscript, Definition 3.21, p.15 (PDF p.16). -/
noncomputable def MaxV (I : Inst) (k : ℕ) (ε : ℝ) : ℝ := Finset.univ.fold max (theta I k ε) (resv I)

end MultiSelectPandora
