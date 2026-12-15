import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P96

noncomputable section

open scoped TensorProduct Kronecker BigOperators

namespace QAlgorithms.Papers.Independent.Intakethird100.P96

open QAlgorithms.Papers.Independent.Information100.P26 (Mat)

/-- Lemma 9, PDF p.11. The hypothesis is the sum of commutators in (30). -/
theorem diagonal_relative_unitaries (d : ℕ) (hd : 2 ≤ d)
    (U V : Fin d → Matrix.unitaryGroup (Fin d) ℂ)
    (hcomm : ∀ A B : Mat d,
      (∑ i : Fin d, ∑ j : Fin d,
        (((star (U i : Mat d) * A * (U i : Mat d)) ⊗ₖ coordinateProjection i) *
            (coordinateProjection j ⊗ₖ (star (V j : Mat d) * B * (V j : Mat d))) -
          (coordinateProjection j ⊗ₖ (star (V j : Mat d) * B * (V j : Mat d))) *
            ((star (U i : Mat d) * A * (U i : Mat d)) ⊗ₖ coordinateProjection i))) = 0) :
    ∃ Ubase Vbase : Matrix.unitaryGroup (Fin d) ℂ,
      ∀ k : Fin d, ∀ i j : Fin d, i ≠ j →
        (star (Ubase : Mat d) * (U k : Mat d)) i j = 0 ∧
        (star (Vbase : Mat d) * (V k : Mat d)) i j = 0 := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P96

end

