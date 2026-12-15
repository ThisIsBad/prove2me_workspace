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

/-- Lemma 3.4 (p. 11), the Riemannian three-point inequality. Let `η*_x` be a stationary point of
`ℓ_x` with `ℓ_x(0) ≥ ℓ_x(η*_x)`, and suppose `Ω` is open, `f` is `L`-retraction-smooth and
retraction-convex in `Ω` and `g` is retraction-convex in `Ω` (Assumption 3.3), with `0 < L̃` and `L < L̃`.
Retraction-smoothness is Definition 3.1 as printed: (3.2) for `x ∈ Ω` and `η` with `R_x(η) ∈ Ω`.
If `x` and `z = R_x(η*_x)` lie in `Ω`, then for every `ξ_x ∈ T_xM` with `y = R_x(ξ_x) ∈ Ω`,
`F(z) ≤ F(y) + (L̃/2)(‖ξ_x‖²_x − ‖ξ_x − η*_x‖²_x)`. -/
theorem lemma_3_4
    (f g : M → ℝ) (grad : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M)
    (L Ltilde : ℝ) (Ω : Set M)
    (hP : StandingAssumptions f g grad R) (hLt : 0 < Ltilde) (hL : L < Ltilde)
    (hΩ : IsOpen Ω) (hfs : RiemProxGrad.Global.IsLRetractionSmooth R f grad L Ω)
    (hfc : IsRetractionConvexDiff f R Ω)
    (hgc : IsRetractionConvex g R Ω)
    (x : M) (ηs : TangentSpace 𝓘(ℝ, E) x)
    (hstat : (0 : TangentSpace 𝓘(ℝ, E) x) ∈ RiemProxGrad.Global.clarkeSubdiff (ell grad g R Ltilde x) ηs)
    (hdec : ell grad g R Ltilde x ηs ≤ ell grad g R Ltilde x 0)
    (hx : x ∈ Ω) (hz : R x ηs ∈ Ω) (ξ : TangentSpace 𝓘(ℝ, E) x) (hy : R x ξ ∈ Ω) :
    objective f g (R x ηs) ≤ objective f g (R x ξ) + Ltilde / 2 * (‖ξ‖ ^ 2 - ‖ξ - ηs‖ ^ 2) := by sorry

end RiemProxGrad.Rate

