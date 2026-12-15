import Mathlib
import Definitions.Def_ProjLikeRetr_Retractor_IsSubmanifold
import Definitions.Def_ZORiem_RGD_IsRetraction
import Definitions.Def_ZORiem_RGD_rgrad
import Definitions.Def_ZORiem_RGD_zoGrad

open MeasureTheory ProbabilityTheory ProjLikeRetr.Retractor
open scoped InnerProductSpace

namespace ZORiem.RGD

/-- Proposition 2.1(b), p. 8, with the factor `L²` its proof (p. 9) gives (the page prints `L`, which
is false for large `L`): under Assumption 2.1, at every `x ∈ M` and for every `µ > 0`, the estimator is
integrable and `‖grad f(x)‖² ≤ 2‖E g_µ(x)‖² + (µ²/2)L²(d+6)³`. -/
theorem proposition_2_1_b {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Set E) (d : ℕ) (hM : IsSubmanifold 1 d M)
    (R : E → E → E) (hR : IsRetraction M R)
    (f : E → ℝ) (hf : Differentiable ℝ f) (L : ℝ) (hL : 0 ≤ L)
    (hA21 : ∀ x ∈ M, ∀ η ∈ tangentSpace M x,
      |f (R x η) - f x - ⟪rgrad M f x, η⟫_ℝ| ≤ L / 2 * ‖η‖ ^ 2)
    (x : E) (hx : x ∈ M) (mu : ℝ) (hmu : 0 < mu) :
    Integrable (zoGrad M R f mu x) (stdGaussian E) ∧
    ‖rgrad M f x‖ ^ 2 ≤
      2 * ‖∫ u₀, zoGrad M R f mu x u₀ ∂(stdGaussian E)‖ ^ 2 +
        mu ^ 2 / 2 * L ^ 2 * ((d : ℝ) + 6) ^ 3 := by sorry

end ZORiem.RGD

