import Mathlib
import Definitions.Def_Arxiv1611_09952_Basic

open MeasureTheory Filter Topology Asymptotics

namespace Arxiv1611_09952

theorem global_perturbation_formula (k : ℝ) (hk : 0 < k) (D₁ D₂ : Set E3)
    (hD₁ : IsObstacle D₁) (hD₂ : IsObstacle D₂) (u₁ u₂ : E3 → E3 → ℂ)
    (hu₁ : ∀ α ∈ Metric.sphere (0 : E3) 1, IsScatteringSolution D₁ .dirichlet k α (u₁ α))
    (hu₂ : ∀ α ∈ Metric.sphere (0 : E3) 1, IsScatteringSolution D₂ .dirichlet k α (u₂ α))
    (A₁ A₂ : E3 → E3 → ℂ)
    (hA₁ : ∀ α ∈ Metric.sphere (0 : E3) 1, HasScatteringAmplitude k α (u₁ α) (fun β => A₁ β α))
    (hA₂ : ∀ α ∈ Metric.sphere (0 : E3) 1, HasScatteringAmplitude k α (u₂ α) (fun β => A₂ β α)) :
    ∀ β ∈ Metric.sphere (0 : E3) 1, ∀ α ∈ Metric.sphere (0 : E3) 1,
      4 * (Real.pi : ℂ) * (A₁ β α - A₂ β α) =
        ∫ s, (u₁ α s * boundaryDeriv (openExterior D₂) (outerNormal (D₁ ∪ D₂) s) (u₂ (-β)) s -
            boundaryDeriv (openExterior D₁) (outerNormal (D₁ ∪ D₂) s) (u₁ α) s * u₂ (-β) s)
          ∂(surfaceMeasure (frontier (D₁ ∪ D₂))) := by sorry

end Arxiv1611_09952

