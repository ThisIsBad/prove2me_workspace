import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace RBMSensitivity

/-- `ℝ^J` with the Euclidean inner product and norm: arXiv:1907.00472v2, §1.4, p.4.

**Formalization Note.** All vectors of the paper live in this type. Vectors are columns. -/
abbrev E (J : ℕ) : Type := EuclideanSpace ℝ (Fin J)

end RBMSensitivity
