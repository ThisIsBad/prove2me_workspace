import Mathlib
import Definitions.Def_RiemOpt_BFGS_Setting

open Bundle Manifold
open scoped ContDiff

namespace RiemOpt.BFGS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

theorem rate_display
    (f : M → ℝ) (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M) (c₁ c₂ : ℝ)
    (x : ℕ → M) (p : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k)) (α : ℕ → ℝ)
    (B : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k) →L[ℝ] TangentSpace 𝓘(ℝ, E) (x k) →L[ℝ] ℝ)
    (T : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k) ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (x (k + 1)))
    (hrun : IsBFGSRun f R c₁ c₂ x p α B T)
    (hiso : ∀ k (v : TangentSpace 𝓘(ℝ, E) (x k)), ‖T k v‖ = ‖v‖)
    (hB0symm : ∀ v w : TangentSpace 𝓘(ℝ, E) (x 0), B 0 v w = B 0 w v)
    (hB0 : ∃ c > 0, ∀ v : TangentSpace 𝓘(ℝ, E) (x 0), c * ‖v‖ ^ 2 ≤ B 0 v v)
    (m Mc : ℝ) (hconv : UniformlyConvexOnSublevel f R x m Mc)
    (xstar : M) (hmin : ∀ y : M, f xstar ≤ f y)
    (hreach : ∀ k, ∃ q : TangentSpace 𝓘(ℝ, E) (x k), R (x k) q = xstar)
    (r κ ρ σ : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (hκ : 0 < κ) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hgood : HasGoodIndices (cosTheta x p α B) (rayleighQ x p α B) r κ ρ σ) :
    ∀ k : ℕ, f (x (k + 1)) - f xstar ≤
      (1 - (1 - c₂) / Mc * c₁ * (κ ^ 2 * ρ / σ) * (2 * m)) ^ ⌊r * (k + 1)⌋₊ *
        (f (x 0) - f xstar) := by sorry

end RiemOpt.BFGS

