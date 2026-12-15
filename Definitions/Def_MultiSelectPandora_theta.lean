import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_OPThat

namespace MultiSelectPandora

/-- **The threshold `θ = OPT^/ε`.** Beyhaghi–Han–Luqman manuscript, p.9 (PDF p.10). Values below `θ` are small, values at or
above it large.

**Formalization Note.** At `OPT = 0` the threshold is `0`; items that divide by it carry `0 < OPT`. -/
noncomputable def theta (I : Inst) (k : ℕ) (ε : ℝ) : ℝ := OPThat I k / ε

end MultiSelectPandora
