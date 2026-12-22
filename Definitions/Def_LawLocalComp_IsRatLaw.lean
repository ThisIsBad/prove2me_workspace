import Mathlib
import Definitions.Def_LawLocalComp_Law

namespace LawLocalComp

/-- **A rational law.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), §1, p.2 ("one finite nonnegative rational law"; "rational law-local conditional-mean maps").

`IsRatLaw X`: every atom of `X` and the mass of every atom are rational numbers. -/
def IsRatLaw (X : Law) : Prop :=
  ∀ x ∈ X.w.support, (∃ q : ℚ, (q : ℝ) = x) ∧ ∃ q : ℚ, (q : ℝ) = X.w x

end LawLocalComp
