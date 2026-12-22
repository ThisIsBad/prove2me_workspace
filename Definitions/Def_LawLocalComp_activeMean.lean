import Mathlib
import Definitions.Def_LawLocalComp_activity

namespace LawLocalComp

/-- **The active mean `ν = E[R | R > 0]` of `X = b + R`.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), §7, p.13 ("ν = E[R | R > 0]; the unconditional mean may be arbitrarily smaller"); Lemma 8.1,
p.14 (`ν = E[∆K | K > 0]`).

`activeMean X b = E[X − b] / P(X > b)`; for `X ≥ b` this is `E[X − b | X > b]`. -/
noncomputable def activeMean (X : Law) (b : ℝ) : ℝ :=
  (∑ x ∈ X.w.support, (x - b) * X.w x) / activity X b

end LawLocalComp
