import Mathlib
import Definitions.Def_LawLocalComp_IsRatLaw
import Definitions.Def_LawLocalComp_mean
import Definitions.Def_LawLocalComp_IsCondMean

namespace LawLocalComp

/-- **A rational conditional-mean output preserving means and point masses.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), Theorem 1.1, p.2 ("rational law-local conditional-mean maps … preserve means and point
masses").

`IsGoodOutput X Y`: `Y` is rational, `Y` is a conditional-mean replacement of `X`, `E Y = E X`,
and if `X` is the point mass at `t` then so is `Y`. -/
def IsGoodOutput (X Y : Law) : Prop :=
  IsRatLaw Y ∧ IsCondMean X Y ∧ mean Y = mean X ∧
    ∀ t : ℝ, X.w = Finsupp.single t 1 → Y.w = Finsupp.single t 1

end LawLocalComp
