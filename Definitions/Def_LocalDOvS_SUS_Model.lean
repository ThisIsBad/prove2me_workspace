import Mathlib

open MeasureTheory

namespace LocalDOvS.SUS

/-- A simulation model (Zhang–Zheng–Lavaei, arXiv:2012.02427v2, §2, pp.8–9: the triad of the
decision space, the space of randomness `(Y, B_Y)` and the function `F`), given by what an
algorithm can observe: for each decision `x`, the law `law x` on `ℝ` of one simulation output
`F(x, ξ_x)`.

**Formalization Note.** Decisions are natural numbers; only `x ∈ [N] = {1, …, N}` are ever
simulated by the algorithms of this mission (`IsValidAlg`), so the laws at other `x` are an
unused parameter. Every law is a probability measure. Replacing `(Y, B_Y, F)` by the laws of the
outputs changes nothing an algorithm can see: independent replications are modelled by the
product tape `tapeMeasure`. -/
structure Model where
  /-- The law of one simulation output `F(x, ξ_x)` at decision `x`. -/
  law : ℕ → Measure ℝ
  /-- Each output law is a probability measure. -/
  isProb : ∀ x, IsProbabilityMeasure (law x)

end LocalDOvS.SUS
