import Mathlib
open Classical

namespace LawLocalComp

/-- **The cells of Lemma 7.2.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), Lemma 7.2, p.13 ("Partition each residual into {0}, (0, δν), ratio-ρ intervals in [δν, 3νr),
and one tail cell [3νr, ∞)").

For baseline `b`, active mean `ν` and residual `R = x − b`, `cellKey r δ ρ b ν x` is `−2` on `R ≤ 0`,
`−1` on `0 < R < δν`, `−3` on `R ≥ 3νr`, and otherwise the `i ≥ 0` with
`δνρ^i ≤ R < δνρ^{i+1}`, i.e. the cell `[δνρ^i, min{δνρ^{i+1}, 3νr})`.

**Formalization Note.** The ratio-`ρ` intervals are anchored at `δν` (a reading of "ratio-ρ intervals in
[δν, 3νr)"). -/
noncomputable def cellKey (r : ℕ) (δ ρ b ν : ℝ) (x : ℝ) : ℤ :=
  if x - b ≤ 0 then -2
  else if x - b < δ * ν then -1
  else if 3 * ν * r ≤ x - b then -3
  else ⌊Real.logb ρ ((x - b) / (δ * ν))⌋

end LawLocalComp
