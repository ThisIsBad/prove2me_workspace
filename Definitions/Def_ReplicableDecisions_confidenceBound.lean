import Mathlib

namespace ReplicableDecisions

open Classical in
/-- **The confidence lower bound** `log(1/(4β)) / (−2 log(1 − s²))`, "read as zero if s₁ = 1". Chen,
*Replicable Decisions in Finite Experiments*, STOC 2027 submission (sha256 52d181db…), Theorem 3.1,
p.10 (PDF p.12), and Proposition 3.9, p.14 (PDF p.16).

**Formalization Note.** Proposition 3.9 prints the denominator as `2 log(1/(1 − s²))`, the same
number. The case `s = 1` is written out rather than left to `Real.log 0 = 0`. -/
noncomputable def confidenceBound (β s : ℝ) : ℝ :=
  if s = 1 then 0 else Real.log (1 / (4 * β)) / (-2 * Real.log (1 - s ^ 2))

end ReplicableDecisions
