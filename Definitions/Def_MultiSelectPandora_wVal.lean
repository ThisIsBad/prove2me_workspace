import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_theta
import Definitions.Def_MultiSelectPandora_DS

namespace MultiSelectPandora

/-- **The value `w_i`**: `D^S(v_i)` if `v_i < θ`, and `v_i` otherwise. Beyhaghi–Han–Luqman manuscript, §3.3, p.14 (PDF p.15). -/
noncomputable def wVal (I : Inst) (k : ℕ) (ε : ℝ) (i : Fin I.n) (j : Fin (I.s i)) : ℝ :=
  if I.val i j < theta I k ε then DS I k ε (I.val i j) else I.val i j

end MultiSelectPandora
