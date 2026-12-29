import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz

/-- Euclidean state space with the source's Euclidean norm. -/
abbrev SDEState (d : ℕ) := EuclideanSpace ℝ (Fin d)

end EthierKurtz
