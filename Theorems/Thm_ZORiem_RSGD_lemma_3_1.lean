import Mathlib
import Definitions.Def_ProjLikeRetr_Retractor_IsSubmanifold
import Definitions.Def_ProjLikeRetr_Retractor_tangentBundle
import Definitions.Def_ZORiem_RGD_IsRetraction
import Definitions.Def_ZORiem_RGD_rgrad
import Definitions.Def_ZORiem_RSGD_zoGradBatch

open MeasureTheory ProbabilityTheory ProjLikeRetr.Retractor
open scoped InnerProductSpace

namespace ZORiem.RSGD

theorem lemma_3_1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Set E) (d : ℕ) (hM : IsSubmanifold 1 d M)
    (R : E → E → E) (hR : ZORiem.RGD.IsRetraction M R)
    {Ξ : Type*} [MeasurableSpace Ξ] (Pξ : Measure Ξ) [IsProbabilityMeasure Pξ]
    (F : E → Ξ → ℝ) (hFmeas : Measurable (Function.uncurry F))
    (f : E → ℝ) (hf : Differentiable ℝ f) (L : ℝ) (hL : 0 ≤ L)
    (hF21 : ∀ᵐ ξ ∂Pξ, Differentiable ℝ (fun y => F y ξ) ∧
      ∀ x ∈ M, ∀ η ∈ tangentSpace M x,
        |F (R x η) ξ - F x ξ - ⟪ZORiem.RGD.rgrad M (fun y => F y ξ) x, η⟫_ℝ| ≤ L / 2 * ‖η‖ ^ 2)
    (σ : ℝ)
    (hA23 : ∀ x ∈ M,
      Integrable (fun ξ => F x ξ) Pξ ∧ ∫ ξ, F x ξ ∂Pξ = f x ∧
      Integrable (fun ξ => ZORiem.RGD.rgrad M (fun y => F y ξ) x) Pξ ∧
      ∫ ξ, ZORiem.RGD.rgrad M (fun y => F y ξ) x ∂Pξ = ZORiem.RGD.rgrad M f x ∧
      ∫⁻ ξ, ENNReal.ofReal (‖ZORiem.RGD.rgrad M (fun y => F y ξ) x - ZORiem.RGD.rgrad M f x‖ ^ 2) ∂Pξ ≤
        ENNReal.ofReal (σ ^ 2))
    (x : E) (hx : x ∈ M) (mu : ℝ) (hmu : 0 < mu) (m : ℕ) (hm : 1 ≤ m) :
    ∫⁻ s, ENNReal.ofReal (‖zoGradBatch M R F mu m x s - ZORiem.RGD.rgrad M f x‖ ^ 2) ∂(batchLaw E Pξ m) ≤
      ENNReal.ofReal (mu ^ 2 * L ^ 2 * ((d : ℝ) + 6) ^ 3 + 8 * ((d : ℝ) + 4) / m * σ ^ 2 +
        8 * ((d : ℝ) + 4) / m * ‖ZORiem.RGD.rgrad M f x‖ ^ 2) := by sorry

end ZORiem.RSGD

