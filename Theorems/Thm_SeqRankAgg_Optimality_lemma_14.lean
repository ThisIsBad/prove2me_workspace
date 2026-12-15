import Mathlib
import Definitions.Def_SeqRankAgg_Optimality_Model

open MeasureTheory Filter
open scoped ENNReal

namespace SeqRankAgg.Optimality

theorem lemma_14 {m : ℕ} (hm : 1 ≤ m) (M : CompModel m)
    (ρ : (Fin m → ℝ) → ℝ≥0∞)
    (hA1 : A1 ρ) (hA2 : A2 ρ) (hA3 : A3 M ρ)
    (hA4 : A4 M ρ) (hA5 : A5 ρ) (hA7 : A7 M ρ) :
    ∃ κD : ℝ, 0 < κD ∧ ∀ θ ∈ W ρ, ∀ θ' ∈ W ρ,
      SameRank θ θ' → |Dfun M ρ θ' - Dfun M ρ θ| ≤ κD * ‖θ' - θ‖ := by sorry

end SeqRankAgg.Optimality

