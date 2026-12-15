import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_thetaSeq
import Definitions.Def_MultiSelectPandora_MaxV

namespace MultiSelectPandora

/-- **The set of grid points `θ_1, …, θ_m`.** Beyhaghi–Han–Luqman manuscript, Definition 3.21, p.15 (PDF p.16): the points of
`thetaSeq`, and "the last point is `θ_m := MaxV`". -/
def gridPts (I : Inst) (k : ℕ) (ε : ℝ) : Set ℝ := {x | (∃ l, x = thetaSeq I k ε l) ∨ x = MaxV I k ε}

end MultiSelectPandora
