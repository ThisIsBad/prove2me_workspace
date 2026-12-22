import Mathlib
import Definitions.Def_LawLocalComp_Law

namespace LawLocalComp

/-- **The call function `C_X(t) = E (X − t)₊`.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), §3, p.5 ("Write Cµ(t) = ∫ (x−t)+ µ(dx)").

`call X t = ∑_x P(X = x) · max (x − t) 0`. -/
noncomputable def call (X : Law) (t : ℝ) : ℝ := ∑ x ∈ X.w.support, X.w x * max (x - t) 0

end LawLocalComp
