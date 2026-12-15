import Mathlib
import Definitions.Def_ProjLikeRetr_Retractor_IsSubmanifold
import Definitions.Def_ZORiem_RGD_IsRetraction
import Definitions.Def_ZORiem_RGD_rgrad
import Definitions.Def_ZORiem_RGD_zoGrad

open MeasureTheory ProbabilityTheory ProjLikeRetr.Retractor
open scoped InnerProductSpace

namespace ZORiem.RGD

/-- Proposition 2.1(c), p. 8: under Assumption 2.1, at every `x ∈ M` and for every `µ > 0`, the second
moment of the estimator satisfies `E‖g_µ(x)‖² ≤ (µ²/2)L²(d+6)³ + 2(d+4)‖grad f(x)‖²` (as a lower
Lebesgue integral, so the bound also asserts finiteness). -/
theorem proposition_2_1_c {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Set E) (d : ℕ) (hM : IsSubmanifold 1 d M)
    (R : E → E → E) (hR : IsRetraction M R)
    (f : E → ℝ) (hf : Differentiable ℝ f) (L : ℝ) (hL : 0 ≤ L)
    (hA21 : ∀ x ∈ M, ∀ η ∈ tangentSpace M x,
      |f (R x η) - f x - ⟪rgrad M f x, η⟫_ℝ| ≤ L / 2 * ‖η‖ ^ 2)
    (x : E) (hx : x ∈ M) (mu : ℝ) (hmu : 0 < mu) :
    ∫⁻ u₀, ENNReal.ofReal (‖zoGrad M R f mu x u₀‖ ^ 2) ∂(stdGaussian E) ≤
      ENNReal.ofReal (mu ^ 2 / 2 * L ^ 2 * ((d : ℝ) + 6) ^ 3 + 2 * ((d : ℝ) + 4) * ‖rgrad M f x‖ ^ 2) := by sorry

end ZORiem.RGD

