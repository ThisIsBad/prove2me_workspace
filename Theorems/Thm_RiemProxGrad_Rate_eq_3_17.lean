import Mathlib
import Definitions.Def_RiemOpt_BFGS_Setting
import Definitions.Def_RiemOpt_FR_Setting
import Definitions.Def_RiemProxGrad_Global_Setting
import Definitions.Def_RiemProxGrad_Rate_Setting

open Bundle Manifold Filter
open scoped ContDiff

namespace RiemProxGrad.Rate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- Display (3.17) in the proof of Theorem 3.2 (p. 12). Under Assumptions 3.1, 3.3 and 3.4, for a
run of Algorithm 1, an accumulation point `x*` of `{x_k}` and every `k`:
`F(x_{k+1}) − F(x*) ≤ (L̃/2)(‖R_{x_k}⁻¹(x*)‖² − ‖R_{x_k}⁻¹(x*) − η*_{x_k}‖²)
  ≤ (L̃/2)(‖R_{x_k}⁻¹(x*)‖² − ‖R_{x_{k+1}}⁻¹(x*)‖²) + (L̃/2) κ_Ω ‖η*_{x_k}‖²`. -/
theorem eq_3_17
    (f g : M → ℝ) (grad : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M)
    (Rinv : (x : M) → M → TangentSpace 𝓘(ℝ, E) x) (L Ltilde κ : ℝ) (Ω : Set M)
    (x : ℕ → M) (η : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k))
    (hP : StandingAssumptions f g grad R) (hLt : 0 < Ltilde) (hL : L < Ltilde)
    (h31 : Assumption31 (objective f g) (x 0))
    (h33 : Assumption33 f g grad R L (x 0) Ω)
    (hinv : IsInverseRetractionOn R Rinv Ω) (h34 : Assumption34 Rinv Ω κ)
    (hrun : IsRPGRun grad g R Ltilde x η)
    (hsel : ∀ k, Rinv (x k) (x (k + 1)) = η k)
    (xstar : M) (hxstar : MapClusterPt xstar atTop x)
    (k : ℕ) :
    objective f g (x (k + 1)) - objective f g xstar ≤
        Ltilde / 2 * (‖Rinv (x k) xstar‖ ^ 2 - ‖Rinv (x k) xstar - η k‖ ^ 2) ∧
      Ltilde / 2 * (‖Rinv (x k) xstar‖ ^ 2 - ‖Rinv (x k) xstar - η k‖ ^ 2) ≤
        Ltilde / 2 * (‖Rinv (x k) xstar‖ ^ 2 - ‖Rinv (x (k + 1)) xstar‖ ^ 2) +
          Ltilde / 2 * κ * ‖η k‖ ^ 2 := by sorry

end RiemProxGrad.Rate

