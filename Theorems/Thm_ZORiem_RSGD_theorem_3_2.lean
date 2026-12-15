import Mathlib
import Definitions.Def_ProjLikeRetr_Retractor_IsSubmanifold
import Definitions.Def_ProjLikeRetr_Retractor_tangentBundle
import Definitions.Def_ZORiem_RGD_IsRetraction
import Definitions.Def_ZORiem_RGD_rgrad
import Definitions.Def_ZORiem_RSGD_iterate

open MeasureTheory ProbabilityTheory ProjLikeRetr.Retractor
open scoped InnerProductSpace ENNReal

namespace ZORiem.RSGD

theorem theorem_3_2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Set E) (d : ℕ) (hM : IsSubmanifold 1 d M)
    (R : E → E → E) (hR : ZORiem.RGD.IsRetraction M R) (hRmeas : Measurable (Function.uncurry R))
    (hPmeas : Measurable (fun x : E => (tangentSpace M x).starProjection))
    {Ξ : Type*} [MeasurableSpace Ξ] (Pξ : Measure Ξ) [IsProbabilityMeasure Pξ]
    (F : E → Ξ → ℝ) (hFmeas : Measurable (Function.uncurry F))
    (f : E → ℝ) (hf : Differentiable ℝ f) (L : ℝ) (hL : 0 < L)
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
    (xstar : E) (hxstar : xstar ∈ M) (hmin : ∀ y ∈ M, f xstar ≤ f y)
    (x₀ : E) (hx₀ : x₀ ∈ M) (mu : ℝ) (hmu : 0 < mu)
    (m : ℕ) (hm : 16 * (d + 4) ≤ m) (N : ℕ) :
    (1 / ((N : ℝ≥0∞) + 1)) * ∑ k ∈ Finset.range (N + 1),
        ∫⁻ ω, ENNReal.ofReal (‖ZORiem.RGD.rgrad M f (iterate M R F mu (1 / L) m x₀ k ω)‖ ^ 2)
          ∂(pathLaw E Pξ m) ≤
      ENNReal.ofReal (4 * L * (f x₀ - f xstar) / ((N : ℝ) + 1) +
        (2 * mu ^ 2 * L ^ 2 * ((d : ℝ) + 6) ^ 3 + 16 * ((d : ℝ) + 4) / m * σ ^ 2)) := by sorry

end ZORiem.RSGD

