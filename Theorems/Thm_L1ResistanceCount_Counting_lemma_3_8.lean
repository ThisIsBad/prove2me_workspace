import Mathlib
import Definitions.Def_L1ResistanceCount_Counting_Obstacle

namespace L1ResistanceCount.Counting

theorem lemma_3_8 {n m : ℕ} (G : WeightedGraph n m) (hG : G.IsConnected)
    (lam : ℝ) (hlam : 1 / (n : ℝ) < lam) (hlam' : lam < 1 / 2) (s : Fin n)
    (x : Vector n) (ξ : ℝ) (hx : nonnegative x)
    (herror : ∀ v, |x v - obstaclePotential G lam s v| ≤ ξ)
    (hsmall : ξ ≤ lam / (12 * maximumDegree G)) :
    support (roundedPotential x ξ) ⊆ support (obstaclePotential G lam s) ∧
    (∀ v, |roundedPotential x ξ v - obstaclePotential G lam s v| ≤ 3 * ξ) ∧
    (∀ v, 0 ≤ residual G s (roundedPotential x ξ) v ∧
      residual G s (roundedPotential x ξ) v ≤ (3 / 2 : ℝ) * lam) ∧
    (∑ v, residual G s (roundedPotential x ξ) v) = 1 := by sorry

end L1ResistanceCount.Counting

