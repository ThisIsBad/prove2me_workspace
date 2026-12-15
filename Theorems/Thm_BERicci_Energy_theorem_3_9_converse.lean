import Mathlib
import Definitions.Def_BERicci_Gamma_Setting
import Definitions.Def_BERicci_Energy_Conditions

namespace BERicci.Energy

open MeasureTheory Filter Topology
open scoped ENNReal

/-- **Theorem 3.9** (p. 33), converse: if `E` is a strongly local Dirichlet form and the metric `d` of `X`
(inducing the topology `τ`) satisfies (MD) and (ED), then `(X, τ, m, E)` is an Energy measure space, which
includes `d = d_E` (3.29). -/
theorem theorem_3_9_converse {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X]
    (m : Measure X) (E : (X → ℝ) → ℝ≥0∞) (hE : BERicci.Gamma.IsDirichletForm m E) (hloc : BERicci.Gamma.IsStronglyLocal m E)
    (S : ℝ → ℝ) (hS : BERicci.Gamma.IsTruncProfile S)
    (hMD : MD m) (hEDa : EDa m E) (hEDb : EDb m E) :
    BERicci.Gamma.IsEnergyMeasureSpace m E S ∧ ∀ x₁ x₂ : X, edist x₁ x₂ = BERicci.Gamma.intrinsicDist m E x₁ x₂ := by sorry

end BERicci.Energy

