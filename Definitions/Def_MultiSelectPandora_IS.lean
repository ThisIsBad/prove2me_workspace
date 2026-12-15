import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_DPData
import Definitions.Def_MultiSelectPandora_wVal
import Definitions.Def_MultiSelectPandora_bVal

namespace MultiSelectPandora

/-- **The program `I^S`.** Beyhaghi–Han–Luqman manuscript, Definition 3.19, p.14 (PDF p.15): "the SSDP of Table 1 with `v_i`
replaced by `w_i` and `E[v_i]` replaced by `b_i`". -/
noncomputable def IS (I : Inst) (k : ℕ) (ε : ℝ) : DPData I.n I.s :=
  ⟨I.c, I.prob, wVal I k ε, wVal I k ε, bVal I k ε⟩

end MultiSelectPandora
