import Mathlib
import Definitions.Def_BSSSampleRobust_Asymptotic_Sampling

open MeasureTheory Filter
open scoped ENNReal Topology

namespace BSSSampleRobust.Asymptotic

theorem lemma_EC2 (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) (hd : 0 < d)
    (f : Vec p (Fin d) → ℝ) (hf : Measurable f)
    (Z : Set (Vec p (Fin d))) (N : ℕ) (hN : 1 ≤ N)
    (data : Fin N → Vec p (Fin d)) (hdata : ∀ j, data j ∈ Z)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 2 * θ₁ ≤ θ₂) :
    transportWorst Z (WassersteinDRO.Duality.empiricalDistribution data) θ₁
        (fun z => (f z : EReal)) ≤
      average (fun j => supremum {z | z ∈ Z ∧ ‖z - data j‖ ≤ θ₂} f) +
      scale (4 * θ₁ / θ₂) (absSup Z f) := by sorry

end BSSSampleRobust.Asymptotic

