import Mathlib
import Definitions.Def_LocalDOvS_SUS_GoodEvent
import Definitions.Def_LocalDOvS_SUS_InMC
import Definitions.Def_LocalDOvS_SUS_tapeMeasure

open MeasureTheory
open scoped NNReal

namespace LocalDOvS.SUS

/-- **The confidence-interval event of the proof of Theorem 2, pp.ec15–ec16**
(Zhang–Zheng–Lavaei, arXiv:2012.02427v2: "By the definition of confidence intervals, we know
`f(x) ≤ f(y)` holds with probability at least `1 − δ/T_max`"), with the corrected union bound.
For every model `M ∈ M_C` on `[N]`, the good event — every interval
`[F̂_n(x) − h(n, σ, α), F̂_n(x) + h(n, σ, α)]` with `x ∈ [N]` and `n ∈ L` contains `f(x)` — fails
with probability at most `δ/2`. It is a union of at most `N(N − 1)` events of probability at
most `α = δ/(2N²)` each.

**Formalization Note.** `F̂_n(x)` is the mean of the first `n` tape entries of `x`; the bound is
on the outer measure of the complement. -/
theorem good_event (N : ℕ) (hN : 2 ≤ N) (σ : ℝ≥0) (hσ : 0 < σ) (ε : ℝ) (hε : 0 < ε)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (M : Model) (hM : InMC N σ M) :
    tapeMeasure M (GoodEvent N σ ε δ (meanFn M))ᶜ ≤ ENNReal.ofReal (δ / 2) := by sorry

end LocalDOvS.SUS

