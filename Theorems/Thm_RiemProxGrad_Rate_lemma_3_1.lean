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

/-- Lemma 3.1 (p. 7). Under Assumption 3.2, every run of Algorithm 1 is a descent method:
`F(x_k) − F(x_{k+1}) ≥ β ‖η*_{x_k}‖²_{x_k}` with `β = (L̃ − L)/2` (3.5). -/
theorem lemma_3_1
    (f g : M → ℝ) (grad : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M)
    (L Ltilde : ℝ) (x : ℕ → M) (η : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k))
    (hP : StandingAssumptions f g grad R) (hLt : 0 < Ltilde) (hL : L < Ltilde)
    (h32 : Assumption32 f g grad R L (x 0))
    (hrun : IsRPGRun grad g R Ltilde x η) (k : ℕ) :
    objective f g (x k) - objective f g (x (k + 1)) ≥ beta L Ltilde * ‖η k‖ ^ 2 := by sorry

end RiemProxGrad.Rate

