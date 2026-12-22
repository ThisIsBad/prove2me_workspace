import Mathlib
import Definitions.Def_LawLocalComp_Law

namespace LawLocalComp

/-- **The mean `E X`.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), §1, p.2 ("They preserve means"); `µ` throughout §§2–4.

`mean X = ∑_x x · P(X = x)`. -/
noncomputable def mean (X : Law) : ℝ := ∑ x ∈ X.w.support, x * X.w x

end LawLocalComp
