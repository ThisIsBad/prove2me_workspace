import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_theta
import Definitions.Def_MultiSelectPandora_MaxV
import Definitions.Def_MultiSelectPandora_gridPts
import Definitions.Def_MultiSelectPandora_topLevel

namespace MultiSelectPandora

/-- **The large-value rounding `D^L`.** Beyhaghi–Han–Luqman manuscript, Definition 3.21, p.15 (PDF p.16): `D^L(v) = v` for
`v < θ`, `D^L(v) = min{θ_l : θ_l ≥ v}` for `θ ≤ v ≤ MaxV`, and `D^L(v) = ⊤` for `v > MaxV`.

**Formalization Note.** The `min` is an `sInf`: the set is nonempty (it holds `MaxV`), finite and bounded below for a valid
instance with `0 < OPT` and `ε > 0`, so `sInf` is its minimum. -/
noncomputable def DL (I : Inst) (k : ℕ) (ε v : ℝ) : ℝ :=
  if v < theta I k ε then v
  else if v ≤ MaxV I k ε then sInf {x | x ∈ gridPts I k ε ∧ v ≤ x}
  else topLevel I k ε

end MultiSelectPandora
