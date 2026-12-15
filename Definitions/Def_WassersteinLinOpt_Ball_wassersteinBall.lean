import Mathlib
import Definitions.Def_WassersteinLinOpt_Ball_wassersteinDist

open MeasureTheory
open scoped ENNReal NNReal

namespace WassersteinLinOpt.Ball

/-- The Wasserstein ball of radius `r` centred at `ν`, Eq. (2), p. 1108:
`𝓑_r(ν) = {μ ∈ 𝒫(X) : W_p(μ, ν) ≤ r}`. -/
def wassersteinBall {X : Type*} [MetricSpace X] [MeasurableSpace X] (p r : ℝ)
    (ν : ProbabilityMeasure X) : Set (ProbabilityMeasure X) :=
  {μ | wassersteinDist p μ ν ≤ ENNReal.ofReal r}

end WassersteinLinOpt.Ball
