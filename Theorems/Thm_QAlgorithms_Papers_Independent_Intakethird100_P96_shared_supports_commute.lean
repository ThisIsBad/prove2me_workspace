import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P96

noncomputable section

open scoped TensorProduct Kronecker BigOperators

namespace QAlgorithms.Papers.Independent.Intakethird100.P96

open QAlgorithms.Papers.Independent.Information100.P26 (Mat)

section SupportAlgebras

variable {B1 B2 B3 : Type*} [CStarAlgebra B1] [CStarAlgebra B2] [CStarAlgebra B3]

/-- Lemma 8, PDF p.10: supports on the common middle factor commute. -/
theorem shared_supports_commute
    [FiniteDimensional ℂ B1] [FiniteDimensional ℂ B2] [FiniteDimensional ℂ B3]
    (A1 : NonUnitalStarSubalgebra ℂ (B1 ⊗[ℂ] B2))
    (A2 : NonUnitalStarSubalgebra ℂ (B2 ⊗[ℂ] B3))
    (hcomm : ∀ a ∈ A1, ∀ b ∈ A2,
      Commute ((TensorProduct.assoc ℂ B1 B2 B3) (a ⊗ₜ[ℂ] (1 : B3)))
        ((1 : B1) ⊗ₜ[ℂ] b)) :
    ∀ x ∈ supportRight (A1 : Set (B1 ⊗[ℂ] B2)), ∀ y ∈ supportLeft (A2 : Set (B2 ⊗[ℂ] B3)), Commute x y := by sorry

end SupportAlgebras

end QAlgorithms.Papers.Independent.Intakethird100.P96

end

