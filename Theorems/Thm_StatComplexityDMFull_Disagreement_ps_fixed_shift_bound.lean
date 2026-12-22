import Mathlib
import Definitions.Def_StatComplexityDMFull_Disagreement_RadonLaw
import Definitions.Def_StatComplexityDMFull_Disagreement_MeanModel
import Definitions.Def_StatComplexityDMFull_Disagreement_Coefficient

set_option autoImplicit false

namespace StatComplexityDMFull.Disagreement

/-- Section E.2.2, final display, p. 106. The comparison model is fixed, outside all integrals. -/
theorem ps_fixed_shift_bound {M A : Type*} [TopologicalSpace M] [DiscreteTopology M]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace A]
    (μ : RadonLaw M) (D : MeanModel M A) (n : M)
    (γ : ℝ) (hγ : Real.exp 1 ≤ γ) :
    ((∫ m, D.mean m (D.optimal m) - D.mean n (D.optimal m) ∂μ.val : ℝ) : EReal) ≤
      (⨅ Δ : {x : ℝ // 0 < x}, ((2 * Δ.val : ℝ) : EReal) +
        ((24 * Real.log (max γ (Real.exp 1)) ^ 2 / γ : ℝ) : EReal) *
          disagreementCoeff μ.val D.optimal (shiftClass (meanClass D) (D.mean n)) Δ.val γ⁻¹) +
      ((γ / 4 * (∫ a, (∫ m, (D.mean m a - D.mean n a) ^ 2 ∂μ.val)
        ∂(posteriorLaw μ.val D.optimal)) : ℝ) : EReal) := by sorry

end StatComplexityDMFull.Disagreement

