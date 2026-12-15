import Mathlib
import Definitions.Def_ProjLikeRetr_Retractor_IsSubmanifold
import Definitions.Def_ZORiem_RGD_IsRetraction
import Definitions.Def_ZORiem_RGD_rgrad
import Definitions.Def_ZORiem_RGD_zoGrad

open MeasureTheory ProbabilityTheory ProjLikeRetr.Retractor
open scoped InnerProductSpace

namespace ZORiem.RGD

/-- Proposition 2.1(a), p. 8: under Assumption 2.1 (with constant `L ≥ 0`, for all `x ∈ M` and all
`η ∈ T_xM`), at every `x ∈ M` and for every `µ > 0` the estimator `g_µ(x)` of (2.5) is integrable in
the Gaussian draw `u₀ ∼ N(0, I_n)` and its bias satisfies `‖E g_µ(x) − grad f(x)‖ ≤ (µL/2)(d+3)^{3/2}`. -/
theorem proposition_2_1_a {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Set E) (d : ℕ) (hM : IsSubmanifold 1 d M)
    (R : E → E → E) (hR : IsRetraction M R)
    (f : E → ℝ) (hf : Differentiable ℝ f) (L : ℝ) (hL : 0 ≤ L)
    (hA21 : ∀ x ∈ M, ∀ η ∈ tangentSpace M x,
      |f (R x η) - f x - ⟪rgrad M f x, η⟫_ℝ| ≤ L / 2 * ‖η‖ ^ 2)
    (x : E) (hx : x ∈ M) (mu : ℝ) (hmu : 0 < mu) :
    Integrable (zoGrad M R f mu x) (stdGaussian E) ∧
    ‖∫ u₀, zoGrad M R f mu x u₀ ∂(stdGaussian E) - rgrad M f x‖ ≤
      mu * L / 2 * ((d : ℝ) + 3) ^ ((3 : ℝ) / 2) := by sorry

end ZORiem.RGD

