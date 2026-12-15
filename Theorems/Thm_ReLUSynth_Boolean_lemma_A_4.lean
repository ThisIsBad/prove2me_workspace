import Mathlib
import Definitions.Def_ReLUSynth_Boolean_Calibrated

namespace ReLUSynth.Boolean

/-- Lemma A.4 (p. 80): a ReLU network (any DAG, any real parameters) whose edge weights, including
the output's, are all nonnegative, with arbitrary hidden and output biases, is monotone and
supermodular on the Boolean cube (every pairwise mixed difference is `≥ 0`). Such a network
cannot represent the query target `g` of Lemma 4.7 (stated for every `r ≥ 1`). -/
theorem lemma_A_4 :
    (∀ {ι α : Type} [Fintype ι] [DecidableEq ι] (N : Net ι α) (W : α → ℝ),
      (∀ (p : Pos ι N.h) (o : α), p.IsEdge → N.occ p = some o → 0 ≤ W o) →
      (∀ x y : ι → Bool, x ≤ y → N.eval W (boolVec x) ≤ N.eval W (boolVec y)) ∧
      (∀ (s t : ι) (x : ι → Bool), s ≠ t →
        0 ≤ mixedDiff (fun y => N.eval W (boolVec y)) s t x)) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ {α : Type} (N : Net (Fin r × Fin 3) α) (W : α → ℝ),
      (∀ (p : Pos (Fin r × Fin 3) N.h) (o : α), p.IsEdge → N.occ p = some o → 0 ≤ W o) →
      ¬ ∀ y : Fin r × Fin 3 → Bool, N.eval W (boolVec y) = bitR (queryTarget r y)) := by sorry

end ReLUSynth.Boolean

