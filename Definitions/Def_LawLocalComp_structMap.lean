import Mathlib
import Definitions.Def_LawLocalComp_tailMap
import Definitions.Def_LawLocalComp_structR

namespace LawLocalComp

/-- **The explicit structured map of Proposition 7.3.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), Proposition 7.3, p.13.

`structMap ε R = tailMap r δ ρ` with `δ = ε/4`, `ρ = 1 + δ` and `r = structR ε R`. -/
noncomputable def structMap (ε : ℚ) (R : Resource) (X : Law) : Law :=
  tailMap (structR ε R) ((ε : ℝ) / 4) (1 + (ε : ℝ) / 4) X

end LawLocalComp
