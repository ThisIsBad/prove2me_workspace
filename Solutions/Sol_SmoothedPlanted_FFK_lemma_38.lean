import Definitions.Def_SmoothedPlanted_FFK_Theta
import Definitions.Def_SmoothedPlanted_FFK_Incompatibility

open scoped BigOperators
open MeasureTheory ProbabilityTheory
open SmoothedPlanted.FFK

noncomputable section

theorem solution : ¬ (∀ {n q : ℕ} (Y : CSP (Fin n) q) (k : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (M : Gram (Fin n × Fin q)) (hM : liftedFeasible (incompatibility Y) k Δ M),
    mass M ≤ (k : ℝ)) := by
  intro h
  classical
  let Y : CSP (Fin 1) 1 := fun e => ⟨fun _ _ => true, fun _ _ => rfl⟩
  have hM : liftedFeasible (incompatibility Y) 0 0
      (Matrix.of fun _ _ : Option (Fin 1 × Fin 1) => (1:ℝ)) := by
    refine ⟨⟨?_, rfl, fun v => rfl, fun v w => zero_le_one, ?_, ?_⟩, ?_⟩
    · have : (Matrix.of fun _ _ : Option (Fin 1 × Fin 1) => (1:ℝ)) =
          Matrix.vecMulVec (fun _ => (1:ℝ)) (star fun _ => (1:ℝ)) := by
        ext i j; simp [Matrix.vecMulVec]
      rw [this]
      exact Matrix.posSemidef_vecMulVec_self_star _
    · have : ∀ v w : Fin 1 × Fin 1, v = w := fun v w => by
        obtain ⟨a, b⟩ := v; obtain ⟨c, d⟩ := w
        simp [Subsingleton.elim a c, Subsingleton.elim b d]
      refine le_of_eq ((Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun w _ => ?_).trans (by simp))
      simp [this x w]
    · have hg : ∀ v w : Fin 1 × Fin 1, ¬ (incompatibility Y).Adj v w := by
        intro v w hvw
        have : v = w := by
          obtain ⟨a, b⟩ := v; obtain ⟨c, d⟩ := w
          simp [Subsingleton.elim a c, Subsingleton.elim b d]
        exact hvw.ne this
      simp [hg]
    · intro i
      simp [variableMass]
  have := h Y 0 0 le_rfl _ hM
  simp [mass] at this
  linarith
