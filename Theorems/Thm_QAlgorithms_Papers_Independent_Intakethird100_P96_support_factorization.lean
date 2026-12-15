import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P96

noncomputable section

open scoped TensorProduct Kronecker BigOperators

namespace QAlgorithms.Papers.Independent.Intakethird100.P96

open QAlgorithms.Papers.Independent.Information100.P26 (Mat)

section SupportAlgebras

variable {B1 B2 B3 : Type*} [CStarAlgebra B1] [CStarAlgebra B2] [CStarAlgebra B3]

/-- §IV.C, equations (21)--(22), PDF p.10: coefficient and generated-support factorization. -/
theorem support_factorization
    [FiniteDimensional ℂ B1] [FiniteDimensional ℂ B2]
    (A : NonUnitalStarSubalgebra ℂ (B1 ⊗[ℂ] B2)) :
    A.toSubmodule ≤ tensorSpan (coefficientLeft (A : Set (B1 ⊗[ℂ] B2)))
      (coefficientRight (A : Set (B1 ⊗[ℂ] B2))) ∧
    tensorSpan (coefficientLeft (A : Set (B1 ⊗[ℂ] B2))) (coefficientRight (A : Set (B1 ⊗[ℂ] B2))) ≤
      tensorSpan (supportLeft (A : Set (B1 ⊗[ℂ] B2))).toSubmodule
        (supportRight (A : Set (B1 ⊗[ℂ] B2))).toSubmodule := by sorry

end SupportAlgebras

end QAlgorithms.Papers.Independent.Intakethird100.P96

end

