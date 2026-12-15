import Mathlib
import Definitions.Def_BSSSampleRobust_Asymptotic_Sampling

open MeasureTheory Filter
open scoped ENNReal Topology

namespace BSSSampleRobust.Asymptotic

theorem lemma_EC1 (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) (hd : 0 < d)
    (f : Vec p (Fin d) → ℝ) (hf : Measurable f)
    (Z : Set (Vec p (Fin d))) (c : Vec p (Fin d)) (hc : c ∈ Z)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 2 * θ₁ ≤ θ₂) :
    momentWorst Z c θ₁ f ≤
      supremum {z | z ∈ Z ∧ ‖z - c‖ ≤ θ₂} f +
      scale (2 * θ₁ / θ₂) (absSup Z f) := by sorry

end BSSSampleRobust.Asymptotic

