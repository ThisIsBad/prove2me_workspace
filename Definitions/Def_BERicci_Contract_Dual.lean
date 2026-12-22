import Mathlib
import Definitions.Def_BERicci_Gamma_Setting

namespace BERicci.Contract

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

variable {X : Type*} [MeasurableSpace X]

section Dual
variable [MetricSpace X] [BorelSpace X]

/-- The dual semigroup of Proposition 3.2 (i), p. 27, pinned by its defining property: `H t` maps
probability measures to probability measures, sends `f m` to `(P_t f) m` for every probability density
`f ∈ L¹ ∩ L²(X, m)`, and is continuous for the weak convergence of probability measures (the topology of
`W_(β)`, p. 25). -/
def IsDualSemigroup (m : Measure X) (P : ℝ → (X → ℝ) → X → ℝ) (H : ℝ → Measure X → Measure X) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    (∀ μ : Measure X, IsProbabilityMeasure μ → IsProbabilityMeasure (H t μ)) ∧
    (∀ f : X → ℝ, MemLp f 2 m → Integrable f m → 0 ≤ᵐ[m] f → ∫ x, f x ∂m = 1 →
      H t (m.withDensity (fun x => ENNReal.ofReal (f x))) =
        m.withDensity (fun x => ENNReal.ofReal (P t f x))) ∧
    (∀ (μs : ℕ → Measure X) (μ : Measure X), (∀ n, IsProbabilityMeasure (μs n)) → IsProbabilityMeasure μ →
      (∀ g : BoundedContinuousFunction X ℝ, Tendsto (fun n => ∫ x, g x ∂(μs n)) atTop (𝓝 (∫ x, g x ∂μ))) →
      ∀ g : BoundedContinuousFunction X ℝ, Tendsto (fun n => ∫ x, g x ∂(H t (μs n))) atTop (𝓝 (∫ x, g x ∂(H t μ))))

/-- `P̃_t f(x) = ∫ f dH_tδ_x` (Proposition 3.2 (ii)). -/
noncomputable def Ptilde (H : ℝ → Measure X → Measure X) (t : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∫ y, f y ∂(H t (Measure.dirac x))

end Dual

end BERicci.Contract
