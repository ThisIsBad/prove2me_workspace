import Mathlib

namespace ImpactInvesting.Portfolio

/-- The `i`-th order statistic of a real tuple: `orderStat x i` is the value of rank `i` (0-based) when
the entries of `x` are sorted increasingly, i.e. `X_{i+1:N}` in the paper's 1-based notation (p. 11). -/
noncomputable def orderStat {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  x (Tuple.sort x i)

/-- The `i`-th induced order statistic (concomitant): the entry of `a` attached to the entry of `x` of
rank `i`, i.e. `α_[i+1:N]` of (6) (p. 11). The order is induced by `x`, never by `a`. -/
noncomputable def inducedOrderStat {N : ℕ} (x a : Fin N → ℝ) (i : Fin N) : ℝ :=
  a (Tuple.sort x i)

/-- `ω ↦ X_{i+1:N}(ω)` for a random sample `X 0, …, X (N-1)`. -/
noncomputable def orderStatRV {Ω : Type*} {N : ℕ} (X : Fin N → Ω → ℝ) (i : Fin N) : Ω → ℝ :=
  fun ω => orderStat (fun j => X j ω) i

/-- `ω ↦ A_[i+1:N](ω)`: the entry of `A` attached to the rank-`i` entry of `X`. -/
noncomputable def inducedOrderStatRV {Ω : Type*} {N : ℕ} (X A : Fin N → Ω → ℝ) (i : Fin N) : Ω → ℝ :=
  fun ω => inducedOrderStat (fun j => X j ω) (fun j => A j ω) i

end ImpactInvesting.Portfolio
