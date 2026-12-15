import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P93

namespace QAlgorithms.Papers.Independent.Intakethird100.P93

universe u

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (C : CrossedModule G H)

/-- Proposition 3.7, PDF p.11: ordinary G1-bundle triviality is equivalent to
bibundle triviality of the actual quotient extension, including its structure map. -/
theorem proposition_3_7 {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
    (R : PrincipalBundle C.t.ker M Q) :
    IsTrivialPrincipal R ↔ IsTrivialIota C R := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P93

