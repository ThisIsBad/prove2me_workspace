import Mathlib
import Definitions.Def_LawLocalComp_cellReplace
import Definitions.Def_LawLocalComp_cellKey
import Definitions.Def_LawLocalComp_baseline
import Definitions.Def_LawLocalComp_activeMean
open Classical

namespace LawLocalComp

/-- **The tail-transfer map of Lemma 7.2.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), Lemma 7.2, p.13 ("Partition each residual into {0}, (0, δν), ratio-ρ intervals in [δν, 3νr), and
one tail cell [3νr, ∞). Replace the full value b + R by its cell mean; fix point masses").

`tailMap r δ ρ X` is `X` itself for a point mass; otherwise, with `b` the least atom and `ν` the
active mean, it replaces `X` on each cell of `cellKey r δ ρ b ν` by the cell's conditional mean. -/
noncomputable def tailMap (r : ℕ) (δ ρ : ℝ) (X : Law) : Law :=
  if X.w.support.card ≤ 1 then X
  else cellReplace X (cellKey r δ ρ (baseline X) (activeMean X (baseline X)))

end LawLocalComp
