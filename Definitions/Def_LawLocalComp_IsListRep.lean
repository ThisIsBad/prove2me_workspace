import Mathlib
import Definitions.Def_LawLocalComp_Law
open Classical

namespace LawLocalComp

/-- **A list of rational (atom, mass) pairs represents a law.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), §1, p.2 ("one finite nonnegative rational law"); §3, p.5 ("Merge equal inputs").

`IsListRep ℓ X`: all entries of `ℓ` are nonnegative and, for every `x`, `P(X = x)` is the sum of the
masses listed at atom `x`. Repeated atoms are allowed and their masses add up. -/
def IsListRep (l : List (ℚ × ℚ)) (X : Law) : Prop :=
  (∀ z ∈ l, 0 ≤ z.1 ∧ 0 ≤ z.2) ∧
    ∀ x : ℝ, X.w x = (l.map fun z => if (z.1 : ℝ) = x then (z.2 : ℝ) else 0).sum

end LawLocalComp
