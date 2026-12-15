import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P24

noncomputable section

open scoped Matrix ComplexConjugate

namespace QAlgorithms.Papers.Independent.Extend50.P24

attribute [local instance] Classical.propDecidable

open QAlgorithms.Papers.Independent.Renew46.P26 (boxContent)

/-- Lemma 2, PDF pp.15-16: any two distinct consecutive-set labels in the
same column force the unnormalized subgroup sum to annihilate that SYT.
The premise is one-way; no false support-iff or SSYT-basis claim is included. -/
theorem consecutive_column_annihilation
    {n : ℕ} {lambda : YoungDiagram} (Y : YoungModel n lambda)
    (A : Finset (Fin n)) (hA : IsConsecutive A) (T : StandardTableau n lambda)
    (hcollision : ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ (T.val i).val.2 = (T.val j).val.2) :
    QAlgorithms.act (subgroupSum Y A) (QAlgorithms.ket T) = 0 := by sorry

end QAlgorithms.Papers.Independent.Extend50.P24

end

