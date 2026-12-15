import Mathlib
import Definitions.Def_LocalDOvS_SUS_DiscConvex
import Definitions.Def_LocalDOvS_SUS_meanFn

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LocalDOvS.SUS

/-- Membership in the class `M_C` of convex models on `X = [N]` with known sub-Gaussian
parameter bound `σ²` (Zhang–Zheng–Lavaei, arXiv:2012.02427v2, Assumptions 1–3, pp.8–10, with
the discrete convexity of §3, p.11):

1. (Assumption 1) `f = meanFn M` is discretely convex on `[N]`;
2. (Assumption 2) for every `x ∈ [N]`, the centred output `F(x, ξ_x) − f(x)` is sub-Gaussian
   with parameter `σ²`.

**Formalization Note.** Sub-Gaussianity is Mathlib's `HasSubgaussianMGF … (σ ^ 2)`:
`E[e^{t(Y − f(x))}] ≤ e^{σ² t² / 2}` for all real `t`, which also forces `E[Y − f(x)] = 0` and
integrability of the output. It is monotone in the parameter, so "upper bound `σ²` on the
parameter" and "parameter `σ²`" coincide. Assumption 3 (`X = [N]`, `d = 1`, `N ≥ 2`) is the
role of `N` here; `N ≥ 2` is a hypothesis of each theorem. -/
def InMC (N : ℕ) (σ : ℝ≥0) (M : Model) : Prop :=
  DiscConvex N (meanFn M) ∧
    ∀ x ∈ Finset.Icc 1 N, HasSubgaussianMGF (fun y => y - meanFn M x) (σ ^ 2) (M.law x)

end LocalDOvS.SUS
