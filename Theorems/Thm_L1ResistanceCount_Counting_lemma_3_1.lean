import Mathlib
import Definitions.Def_L1ResistanceCount_Counting_Obstacle

namespace L1ResistanceCount.Counting

theorem lemma_3_1 {n m : ℕ} (G : WeightedGraph n m) (hG : G.IsConnected)
    (lam : ℝ) (hlam : 1 / (n : ℝ) < lam) (hlam' : lam < 1 / 2) (s : Fin n) :
    (∃! z, IsObstacleMinimizer G lam s z) ∧
    IsObstacleMinimizer G lam s (obstaclePotential G lam s) ∧
    (∀ v, 0 ≤ exactResidual G lam s v ∧ exactResidual G lam s v ≤ lam) ∧
    (∑ v, exactResidual G lam s v) = 1 ∧
    (∀ v, 0 < obstaclePotential G lam s v → exactResidual G lam s v = lam) ∧
    ((support (obstaclePotential G lam s)).card : ℝ) ≤ 1 / lam ∧
    s ∈ support (obstaclePotential G lam s) ∧ exactResidual G lam s s = lam := by sorry

end L1ResistanceCount.Counting

