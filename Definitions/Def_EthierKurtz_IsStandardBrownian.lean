import Definitions.Def_EthierKurtz_SDEState

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- Independent scalar Brownian coordinate processes give standard d-dimensional
Brownian motion. Source paths are continuous and time evaluations measurable. -/
def IsStandardBrownian (P : Measure Ω) (W : ℝ≥0 → Ω → SDEState d) : Prop :=
  (∀ t, Measurable (W t)) ∧
  (∀ ω, Continuous (fun t => W t ω)) ∧
  (∀ i, IsBrownianReal (fun t ω => W t ω i) P) ∧
  iIndepFun (fun i ω t => W t ω i) P

end EthierKurtz
