import Mathlib
import Definitions.Def_Arxiv2608_05214_Basic

open MeasureTheory Filter Topology
open scoped ContDiff

namespace Arxiv2608_05214

theorem ray_expansion_front_amplitude (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q)
    (hsupp : Function.support q ⊆ Set.Ici 0)
    (g : ℝ × ℝ → ℝ) (R : ℝ → ℝ) (hg : IsImpulseResponseTail q g R) :
    ∀ τ : ℝ, g (τ, τ) = -(1 / 2) * (∫ s in (0 : ℝ)..τ, q s) ∧
      HasDerivAt (fun σ => g (σ, σ)) (-(q τ / 2)) τ := by sorry

end Arxiv2608_05214

