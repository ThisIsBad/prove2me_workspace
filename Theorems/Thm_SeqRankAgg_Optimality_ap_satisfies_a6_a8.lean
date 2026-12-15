import Mathlib
import Definitions.Def_SeqRankAgg_Optimality_Model

open MeasureTheory Filter
open scoped ENNReal

namespace SeqRankAgg.Optimality

theorem ap_satisfies_a6_a8 {m : ℕ} (hm : 1 ≤ m) (M : CompModel m)
    (ρ : (Fin m → ℝ) → ℝ≥0∞)
    (hA1 : A1 ρ) (hA2 : A2 ρ) (hA3 : A3 M ρ)
    (hA4 : A4 M ρ) (hA5 : A5 ρ) (hA7 : A7 M ρ)
    (θhat : (n : ℕ) → BanditAlgorithm.BanditHistory (numPairs m) n → (Fin m → ℝ))
    (hθhat : IsMLESelector M ρ θhat)
    (lamStar : (Fin m → ℝ) → Fin (numPairs m) → ℝ)
    (hLam : IsMaxMinSelector M ρ lamStar)
    (δ0 : ℝ) (hδ0 : 0 < δ0) (p : ℝ → ℝ)
    (hpLower : ∀ᶠ c in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |Real.log c| ^ (-(1 / 2 : ℝ) + δ0) ≤ p c)
    (hpZero : Tendsto p (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (Afam : ℝ → BanditAlgorithm.BanditPolicy (numPairs m))
    (hgreedy : IsEpsGreedyFamily θhat lamStar p Afam) :
    A6 M ρ Afam ∧ A8 θhat lamStar Afam := by sorry

end SeqRankAgg.Optimality

