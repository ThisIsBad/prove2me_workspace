import Mathlib
import Definitions.Def_BSSSampleRobust_Asymptotic_Sampling

open MeasureTheory Filter
open scoped ENNReal Topology

namespace BSSSampleRobust.Asymptotic

theorem lemma_EC4 (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) (hd : 0 < d)
    (Ξ Z : Set (Vec p (Fin d))) (hZ : Z ⊆ Ξ)
    (N : ℕ) (hN : 1 ≤ N) (data : Fin N → Vec p (Fin d))
    (hdata : ∀ j, data j ∈ Z) (g : Ξ → ℝ) (hg : Measurable g)
    (hnonneg : ∀ z : Ξ, z.val ∈ Z → 0 ≤ g z) (θ : ℝ) (hθ : 0 ≤ θ) :
    transportWorst Ξ (WassersteinDRO.Duality.empiricalDistribution data) θ
        (truncated Z (extendFrom Ξ g)) =
      transportWorst Z (WassersteinDRO.Duality.empiricalDistribution data) θ
        (fun z => (extendFrom Ξ g z : EReal)) := by sorry

end BSSSampleRobust.Asymptotic

