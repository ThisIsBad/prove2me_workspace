import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace SeqRankAgg.Optimality

theorem lemma_9 {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Wset : Set (Fin m → ℝ)) (hW : IsCompact Wset)
    (δb : ℝ) (hδb : 0 < δb)
    (hA2 : ∀ θ ∈ Wset, ∀ s : ℝ, 0 < s →
      min (δb * s ^ m) 1 ≤ (volume (Metric.ball θ s ∩ Wset)).toReal)
    (ζ : Ω → (Fin m → ℝ) → ℝ) (hζ : Measurable (Function.uncurry ζ))
    (κL : ℝ) (hκL : 0 < κL)
    (hLip : ∀ᵐ ω ∂P, ∀ θ ∈ Wset, ∀ θ' ∈ Wset, |ζ ω θ - ζ ω θ'| ≤ κL * ‖θ - θ'‖)
    (b γ : ℝ) (hγ : 0 < γ) (hguard : δb * (γ / κL) ^ m ≤ 1) :
    P {ω | ∃ θ ∈ Wset, b ≤ ζ ω θ} ≤
      (∫⁻ θ in Wset, P {ω | b - γ ≤ ζ ω θ}) *
        ENNReal.ofReal (κL ^ m / (γ ^ m * δb)) := by sorry

end SeqRankAgg.Optimality

