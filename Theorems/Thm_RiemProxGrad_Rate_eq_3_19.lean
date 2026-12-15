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

/-- Display (3.19) in the proof of Theorem 3.2 (p. 12). Under Assumptions 3.1, 3.3 and 3.4, for a
run of Algorithm 1, an accumulation point `x*` of `{x_k}` and every `k ≥ 1`:
`(1/k) Σ_{s=0}^{k−1} F(x_{s+1}) − F(x*) ≤ (L̃/(2k))(‖R_{x_0}⁻¹(x*)‖² − ‖R_{x_k}⁻¹(x*)‖²)
  + (L̃ κ_Ω / (2βk))(F(x_0) − F(x*))`. -/
theorem eq_3_19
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
    (k : ℕ) (hk : 1 ≤ k) :
    (1 / (k : ℝ)) * ∑ s ∈ Finset.range k, objective f g (x (s + 1)) - objective f g xstar ≤
      Ltilde / (2 * k) * (‖Rinv (x 0) xstar‖ ^ 2 - ‖Rinv (x k) xstar‖ ^ 2) +
        Ltilde * κ / (2 * beta L Ltilde * k) * (objective f g (x 0) - objective f g xstar) := by sorry

end RiemProxGrad.Rate

