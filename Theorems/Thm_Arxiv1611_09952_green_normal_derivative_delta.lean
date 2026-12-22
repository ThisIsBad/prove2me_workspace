import Mathlib
import Definitions.Def_Arxiv1611_09952_Basic

open MeasureTheory Filter Topology Asymptotics

namespace Arxiv1611_09952

theorem green_normal_derivative_delta (k : ℝ) (hk : 0 < k) (D₂ : Set E3) (hD₂ : IsObstacle D₂)
    (G₂ : E3 → E3 → ℂ) (hG₂ : IsDirichletGreen D₂ k G₂)
    (f : E3 → ℂ) (hf : ContinuousOn f (frontier D₂)) (t : E3) (ht : t ∈ frontier D₂)
    (d : E3) (hd : 0 < inner ℝ d (outerNormal D₂ t)) :
    Tendsto (fun r : ℝ => ∫ s, normalDeriv D₂ (fun y => G₂ (t + r • d) y) s * f s
        ∂(surfaceMeasure (frontier D₂))) (𝓝[>] 0) (𝓝 (f t)) := by sorry

end Arxiv1611_09952

