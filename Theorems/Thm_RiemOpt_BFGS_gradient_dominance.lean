import Mathlib
import Definitions.Def_RiemOpt_BFGS_Setting

open Bundle Manifold
open scoped ContDiff

namespace RiemOpt.BFGS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

theorem gradient_dominance
    (f : M → ℝ) (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M) (hR : IsRetraction R)
    (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f)
    (x x₀ xstar : M) (m : ℝ) (hm : 0 < m)
    (hC2 : ContDiff ℝ 2 (f ∘ R x))
    (hconv : Convex ℝ {q : TangentSpace 𝓘(ℝ, E) x | f (R x q) ≤ f x₀})
    (hlow : ∀ q : TangentSpace 𝓘(ℝ, E) x, f (R x q) ≤ f x₀ →
      ∀ v : TangentSpace 𝓘(ℝ, E) x, m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (f ∘ R x)) q v v)
    (hx : f x ≤ f x₀) (hmin : ∀ y : M, f xstar ≤ f y)
    (hreach : ∃ q : TangentSpace 𝓘(ℝ, E) x, R x q = xstar) :
    f x - f xstar ≤ ‖Df (E := E) f x‖ ^ 2 / (2 * m) := by sorry

end RiemOpt.BFGS

