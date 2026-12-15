import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P93

namespace QAlgorithms.Papers.Independent.Intakethird100.P93

universe u

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (C : CrossedModule G H)

/-- Note 3.2, PDF pp.13--14: the actual bundle admits continuous local cocycle
data with sj=si gij and hi=psi∘si, satisfying both printed cocycle identities.
This makes no claim about an unspecified quotient cohomology classification. -/
theorem local_data {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
    (B : Bibundle C M P) : Nonempty (LocalCocycleData C B) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P93

