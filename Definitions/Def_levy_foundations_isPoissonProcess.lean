import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace LevyFoundations
/-- A Poisson counting process, with independent differences in its integer embedding. -/
structure IsPoissonProcess {Ω : Type*} [MeasurableSpace Ω]
    (N : ℝ≥0 → Ω → ℕ) (rate : ℝ≥0) (μ : Measure Ω) : Prop where
  start_zero : N 0 = fun _ => 0
  indep_increments : HasIndepIncrements (fun t ω => (N t ω : ℤ)) μ
  increment_poisson : ∀ (s h : ℝ≥0),
    μ.map (fun ω => N (s + h) ω - N s ω) = poissonMeasure (rate * h)
end LevyFoundations
