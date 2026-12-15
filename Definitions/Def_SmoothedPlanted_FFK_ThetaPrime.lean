import Mathlib

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

namespace SmoothedPlanted.FFK

abbrev Gram (V : Type) := Matrix (Option V) (Option V) ℝ
def mass {V : Type} [Fintype V] (M : Gram V) : ℝ := ∑ v, M (some v) (some v)
def thetaFeasible {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (Δ : ℝ) (M : Gram V) : Prop := by
  classical
  exact M.PosSemidef ∧ M none none = 1 ∧
  (∀ v, M none (some v) = M (some v) (some v)) ∧
  (∀ v w, 0 ≤ M (some v) (some w)) ∧
  (∑ v, ∑ w, if v ≠ w then M (some v) (some w) else 0) ≤ (k : ℝ) * ((k : ℝ) - 1) ∧
  (∑ v, ∑ w, if G.Adj v w then M (some v) (some w) else 0) / 2 ≤ Δ
  -- The division by two counts each unordered edge exactly once.
def thetaPrime {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (Δ : ℝ) : ℝ :=
  sSup {z | ∃ M : Gram V, thetaFeasible G k Δ M ∧ z = mass M}

end SmoothedPlanted.FFK
