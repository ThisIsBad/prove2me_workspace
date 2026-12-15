import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P29

noncomputable section

open MeasureTheory MeasureTheory.Measure

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable Classical.decEq

namespace QAlgorithms.Papers.Independent.Extend50.P29

open QAlgorithms.Papers.Independent.Information100.P32 (evolution)

open QAlgorithms.Papers.Independent.Next46.P39 (inverseSqrt rectAct)

open QAlgorithms.Papers.Independent.Support21.P09 (groupLeftRegular)

/-- PDF pp.4--5, Case 3: the specified tensor-power channel is CPTP,
permutation-covariant and inherits every at-most-k share erasure correction.
Taking A=G with the regular action gives the finite-group construction. -/
theorem finite_group_permutation_code
    {G A I H : Type} [Group G] [Fintype G] [Fintype A] [MulAction G A]
    [Fintype I] [Nonempty I] [Fintype H] [Nonempty H]
    {n k : ℕ} (hkn : k ≤ n)
    (E0 : Superop I (Fin n → H)) (hE0 : IsChannel E0)
    (hcorrect : CorrectsErasedSubsets (H := fun _ : Fin n => H) k E0) :
    IsChannel (tensorEncoding (A := A) E0) ∧
    ErasureCovariant (H := fun _ : Fin n => A → H)
      (fun g : G => copyPermutation (A := A) (I := I) g)
      (fun (g : G) (_ : Fin n) => copyPermutation (A := A) (I := H) g) (tensorEncoding (A := A) E0) ∧
    CorrectsErasedSubsets (H := fun _ : Fin n => A → H) k (tensorEncoding (A := A) E0) := by sorry

end QAlgorithms.Papers.Independent.Extend50.P29

end

