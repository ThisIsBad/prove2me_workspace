import Mathlib
import Definitions.Def_LocalDOvS_SUS_Model

open MeasureTheory

namespace LocalDOvS.SUS

/-- The objective `f(x) := E[F(x, ξ_x)]` of a model (Zhang–Zheng–Lavaei, arXiv:2012.02427v2, §2,
p.8): the mean of the output law at `x`.

**Formalization Note.** This is a Bochner integral, so it is `0` for a non-integrable law; the
models of `InMC` have sub-Gaussian (hence integrable) outputs at every `x ∈ [N]`, so the junk
value never occurs there. -/
noncomputable def meanFn (M : Model) (x : ℕ) : ℝ :=
  ∫ y, y ∂(M.law x)

end LocalDOvS.SUS
