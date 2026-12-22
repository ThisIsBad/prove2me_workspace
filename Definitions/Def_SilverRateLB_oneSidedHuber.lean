import Mathlib

namespace SilverRateLB

/-- **One-sided Huber function** `H_δ`:
`H_δ(z) = 0` for `z ≤ 0`, `z²/2` for `0 ≤ z ≤ δ`, `δz − δ²/2` for `z ≥ δ`, with `δ > 0`.

Ye, Liu, *Silver Rate Is (Almost) Optimal for Gradient Descent*, arXiv:2609.09152, §2.1, p. 6:
"A one-sided version of the classical Huber function [Hub64] is defined by Hδ(z) := 0, z ≤ 0;
z²/2, 0 ≤ z ≤ δ; δz − δ²/2, z ≥ δ, δ > 0."

**Formalization Note** The three printed cases agree on the overlaps `z = 0` and `z = δ`; the
definition takes the first applicable case. It is used only with `δ > 0`. -/
noncomputable def oneSidedHuber (δ z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else if z ≤ δ then z ^ 2 / 2 else δ * z - δ ^ 2 / 2

end SilverRateLB
