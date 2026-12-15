import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P96

noncomputable section

open scoped TensorProduct Kronecker BigOperators

namespace QAlgorithms.Papers.Independent.Intakethird100.P96

open QAlgorithms.Papers.Independent.Information100.P26 (Mat)

/-- Proposition 12, PDF p.18: unital representation block sizes are divisible by `d`. -/
theorem representation_block_divisibility (d : ℕ) (hd : 0 < d)
    (count : ℕ) (n : Fin count → ℕ) (hn : ∀ i, 0 < n i)
    (Phi : Mat d →⋆ₐ[ℂ] ((i : Fin count) → Mat (n i))) :
    ∀ i, d ∣ n i := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P96

end

