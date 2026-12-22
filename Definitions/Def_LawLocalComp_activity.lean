import Mathlib
import Definitions.Def_LawLocalComp_Law

namespace LawLocalComp

/-- **The activity `p = P(R > 0)` of `X = b + R`.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), §7, p.13 ("For a nonconstant law let p = P(R > 0)").

`activity X b = P(X > b)`. -/
noncomputable def activity (X : Law) (b : ℝ) : ℝ := ∑ x ∈ X.w.support with b < x, X.w x

end LawLocalComp
