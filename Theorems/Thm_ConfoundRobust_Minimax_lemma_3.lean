import Mathlib
import Definitions.Def_ConfoundRobust_Minimax_Setting

open MeasureTheory

namespace ConfoundRobust.Minimax

theorem lemma_3 {𝒳 : Type} [MeasurableSpace 𝒳] (m n : ℕ) (hn : 0 < n)
    (μ : Measure (Obs 𝒳 m)) [IsProbabilityMeasure μ]
    (π π0 : 𝒳 → Fin m → ℝ) (hπ : IsPolicy π) (hπ0 : IsPolicy π0)
    (p : ℝ) (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    ∃ E : Set (Fin n → Obs 𝒳 m), MeasurableSet E ∧
      ENNReal.ofReal (1 - p) ≤ Measure.pi (fun _ : Fin n => μ) E ∧
      ∀ ω ∈ E, ∀ u : ℝ → ℝ, IsUnitMonotone u →
        |(n : ℝ)⁻¹ * ∑ i, u (score π π0 (ω i)) - ∫ z, u (score π π0 z) ∂μ| ≤
          9 * Real.sqrt (2 * Real.pi * Real.log (1 / p) / n) := by sorry

end ConfoundRobust.Minimax

