import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_DPData
import Definitions.Def_MultiSelectPandora_wVal
import Definitions.Def_MultiSelectPandora_bVal
import Definitions.Def_MultiSelectPandora_DL

namespace MultiSelectPandora

/-- **The program `I^SL`.** Beyhaghi–Han–Luqman manuscript, Definition 3.23, p.15 (PDF p.16): the marginal reward of `I^S`, and the
transition `sort(α_1, …, α_{k−1}, max{α_k, D^L(w_i)})`, with closed claims as in `I^S`.

**Formalization Note.** The state set is `Levels`; this structure does not mention it, and the rounding is in `x`. -/
noncomputable def ISL (I : Inst) (k : ℕ) (ε : ℝ) : DPData I.n I.s :=
  ⟨I.c, I.prob, wVal I k ε, fun i j => DL I k ε (wVal I k ε i j), bVal I k ε⟩

end MultiSelectPandora
