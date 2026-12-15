import Definitions.Def_QAlgorithms_Papers_Independent_Claimed50_P28

noncomputable section

open MeasureTheory

open scoped BigOperators ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator

namespace QAlgorithms.Papers.Independent.Claimed50.P28

attribute [local instance] Classical.propDecidable Classical.decEq

-- Exact accepted aliases/pairing; unrelated short-name collisions are not reused.

open QAlgorithms.Papers.Independent.Information100.P21 (Op)

open QAlgorithms.Papers.Independent.Frontier18.P17 (hs)

/-- PDF p.3, paragraph after (32): physical rank-one refinement with coarse-graining,
normalization and no loss increase, rather than a rank-one assumption on original seeds. -/
theorem rank_one_refinement {d : ℕ} (hd : 0 < d) (K : TomographyDomain)
    {J : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (haar : Measure (SU d)) (hhaar : IsProbabilityHaar haar)
    (P : J → Op (ChoiBasis d)) (D : J × GroupPair d → Op (ChoiBasis d))
    (hP : Seeds P)
    (hD : TomographyAdmissible (Measure.count.prod (haar.prod haar)) (covariant P) D K) :
    ∃ (n : ℕ) (parent : Fin n → J) (E : Fin n → Op (ChoiBasis d))
      (F : Fin n × GroupPair d → Op (ChoiBasis d)),
      Seeds E ∧ (∀ j, RankOneSeed (E j)) ∧
      (∀ i, ∑ j ∈ Finset.univ.filter (fun j => parent j = i), E j = P i) ∧
      TomographyAdmissible (Measure.count.prod (haar.prod haar)) (covariant E) F K ∧
      eta K (Measure.count.prod (haar.prod haar)) (covariant E) F ≤
        eta K (Measure.count.prod (haar.prod haar)) (covariant P) D := by sorry

end QAlgorithms.Papers.Independent.Claimed50.P28

end

