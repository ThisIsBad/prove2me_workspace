import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P93

namespace QAlgorithms.Papers.Independent.Intakethird100.P93

universe u

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (C : CrossedModule G H)

/-- Proposition 3.8, PDF p.13. R is an existential conclusion. The isomorphism
with ι(R)(lift) is pinned by its projection, twisted right action, and structure map.
The chosen lift projects to the actual type of P. 
Source correction (topology): Printed: the claim uses the p.4 local-section
assumptions and identifies t(G)=G/ker(t) on p.7. Changed: htop explicitly
identifies the quotient topology with the image subspace topology. Why: those
local-section assumptions alone allow the identity R_discrete -> R_usual;
its inverse is not continuous. No closed-image condition is added.
-/
theorem proposition_3_8 (htop : Topology.IsInducing (QuotientGroup.kerLift C.t))
    {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
    (B : Bibundle C M P) (lift : C(M, H))
    (hlift : ∀ p, typeProjection C (lift (B.bundle.proj p)) =
      typeProjection C (B.psi p)) :
    ∃ Q : TopCat.{u},
      ∃ R : PrincipalBundle C.t.ker M Q,
        ∃ e : IotaSpace C R ≃ₜ P,
          (∀ q g, B.bundle.proj (e (iotaClass C R q g)) = R.proj q) ∧
          (∀ q g k, e (iotaClass C R q
            (g * C.alpha (lift (R.proj q)) k)) =
            B.bundle.right.act (e (iotaClass C R q g)) k) ∧
          ∀ q g, B.psi (e (iotaClass C R q g)) =
            C.t g * lift (R.proj q) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P93

