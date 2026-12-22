import Mathlib
import Definitions.Def_LawLocalComp_Law

namespace LawLocalComp

/-- **The baseline `b = min supp X`.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), §7, p.13 ("Write X = b + R = b + ∆K"); Definition 9.1, p.16 ("b = min supp X").

`baseline X` is the least atom of `X` (the support is finite and nonempty). -/
noncomputable def baseline (X : Law) : ℝ := sInf (X.w.support : Set ℝ)

end LawLocalComp
