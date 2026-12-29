import Definitions.Def_FiniteStateContract_Equivalence_BSDE

open MeasureTheory
open scoped NNReal

namespace FiniteStateContract.Equivalence

theorem theorem_3_6 {m l : ℕ} {T : ℝ≥0} (D : Data m l T) (a : Feedback m l)
    (hS : Setting D) (h21 : Assumption21 D) (h31 : Assumption31 D a)
    (K : Contract m T) (hK : IsContract D K) :
    (∀ Y Z α p Q, MeanFieldBackward D a K Y Z α p Q → Nash D K α p) ∧
    (∀ α₀ p₀, Nash D K α₀ p₀ →
      ∃ Y Z α p Q, MeanFieldBackward D a K Y Z α p Q ∧
        (∀ᵐ x ∂(D.P.prod (volume.restrict (Set.Icc (0 : ℝ) T))),
          α x.2.toNNReal x.1 = α₀ x.2.toNNReal x.1) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), p t.toNNReal = p₀ t.toNNReal)) := by sorry

end FiniteStateContract.Equivalence

