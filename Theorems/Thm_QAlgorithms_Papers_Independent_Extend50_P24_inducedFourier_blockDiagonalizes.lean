import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P24

noncomputable section

open scoped Matrix ComplexConjugate

namespace QAlgorithms.Papers.Independent.Extend50.P24

attribute [local instance] Classical.propDecidable

open QAlgorithms.Papers.Independent.Renew46.P26 (boxContent)

/-- §3.3, PDF pp.10-11: the specified three-step construction is an isometric
padded block diagonalization for every finite group and unitary sigma.
No general efficiency or automatic clean-ancilla removal is asserted. -/
theorem inducedFourier_blockDiagonalizes
    {G C : Type*} [Group G] [Fintype G] [Fintype C]
    (H : Subgroup G) [Fintype H] (T : LeftTransversal H C)
    (DG : FourierData G) (DH : FourierData H)
    (hG : IsUnitaryBetween (groupFourier DG))
    (hH : IsUnitaryBetween (groupFourier DH))
    (sigma : Fin DH.labels) (u : Fin (DH.dimension sigma)) :
    let M := inducedFourier H T DG DH sigma u
    Mᴴ * M = 1 ∧
    ∀ g (v : EuclideanSpace ℂ (C × Fin (DH.dimension sigma))),
      applyMatrix M (QAlgorithms.act (inducedAction H T DH sigma g) v) =
        fourierAction DG g (applyMatrix M v) := by sorry

end QAlgorithms.Papers.Independent.Extend50.P24

end

