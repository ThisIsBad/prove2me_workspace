import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_Phi

namespace MultiSelectPandora

/-- **`φ(x) := Φ(M, α)` for any state `α` with `α_k = x`.** Beyhaghi–Han–Luqman manuscript, Definition 3.21, p.15 (PDF p.16). -/
noncomputable def phi (I : Inst) (x : ℝ) : ℝ := Phi I Finset.univ x

end MultiSelectPandora
