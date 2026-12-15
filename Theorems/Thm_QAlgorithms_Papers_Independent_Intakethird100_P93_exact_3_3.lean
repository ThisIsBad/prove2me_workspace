import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P93

namespace QAlgorithms.Papers.Independent.Intakethird100.P93

universe u

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (C : CrossedModule G H)

/-- The main existence statement (3.3), PDF p.12, previewed pp.1--2.
Equality of isomorphism classes is presented by geometric isomorphisms: the first
clause says precisely that the actual extension induces an injection on classes;
the second says its essential image is precisely the identically unit type. The
extension is Q×ker(t)G with structure map [q,g]↦t(g), not a free map variable.
No surjectivity of Type onto all continuous type maps is asserted. 
Source correction (topology): Printed: the claim uses the p.4 local-section
assumptions and identifies t(G)=G/ker(t) on p.7. Changed: htop explicitly
identifies the quotient topology with the image subspace topology. Why: those
local-section assumptions alone allow the identity R_discrete -> R_usual;
its inverse is not continuous. No closed-image condition is added.
-/
theorem exact_3_3 (htop : Topology.IsInducing (QuotientGroup.kerLift C.t))
    {M : Type u} [TopologicalSpace M] :
    (∀ (Q R : TopCat.{u}) (B : PrincipalBundle C.t.ker M Q)
      (D : PrincipalBundle C.t.ker M R),
      IotaIsomorphic C B D ↔ PrincipalIsomorphic B D) ∧
    (∀ (P : TopCat.{u}) (B : Bibundle C M P),
      HasUnitType C B ↔ ∃ (Q : TopCat.{u}) (R : PrincipalBundle C.t.ker M Q),
        IotaToBibundleIsomorphic C R B) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P93

