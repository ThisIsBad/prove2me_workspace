import Definitions.Def_QAlgorithms_Papers_Independent_Support21_P06

noncomputable section

namespace QAlgorithms.Papers.Independent.Support21.P06

open scoped BigOperators

open QAlgorithms.Papers.Independent.Renew46.P26 (Adjacent nextPosition)

attribute [local instance] Classical.propDecidable

/-- Proposition 3.2, both parts and all operator identities (PDF pp.8–9).
The inverse laws pin down the endomorphism interpretation of every fraction.
Braid indices are valid adjacent generator pairs, correcting the printed upper
bound; all compositions retain the continuation "whenever both sides are well
defined". No pairwise-distinctness restriction is imposed on the weight. -/
theorem localIntertwiners
    (n : ℕ) (hn : 0 < n) (q : ℂ) (hq : GenericParameter q)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : AffineAction n q V) (t : Fin n → ℂ) (ht : TorusWeight t)
    (i : Adjacent n) (hi : t i.val ≠ t (nextPosition i)) :
    (∀ m, IsGeneralizedWeightVector A t m →
      (A.x (nextPosition i) - A.x i.val)
        (differenceInverse A t i.val (nextPosition i) m) = m ∧
      differenceInverse A t i.val (nextPosition i)
        ((A.x (nextPosition i) - A.x i.val) m) = m ∧
      IsGeneralizedWeightVector A (permuteWeight (simplePerm i) t)
        (tauGeneralized A t i m) ∧
      A.x i.val (tauGeneralized A t i m) =
        tauGeneralized A t i (A.x (nextPosition i) m) ∧
      A.x (nextPosition i) (tauGeneralized A t i m) =
        tauGeneralized A t i (A.x i.val m) ∧
      (∀ j, j ≠ i.val → j ≠ nextPosition i →
        A.x j (tauGeneralized A t i m) = tauGeneralized A t i (A.x j m)) ∧
      tauGeneralized A (permuteWeight (simplePerm i) t) i (tauGeneralized A t i m) =
        (((q • A.x (nextPosition i) - q⁻¹ • A.x i.val) *
          (q • A.x i.val - q⁻¹ • A.x (nextPosition i))) *
          differenceInverse A t i.val (nextPosition i) *
          differenceInverse A t (nextPosition i) i.val) m) ∧
    (∀ j : Adjacent n,
      (i.val.val + 1 < j.val.val ∨ j.val.val + 1 < i.val.val) →
      WordDefined [i, j] t → WordDefined [j, i] t →
      ∀ m, IsGeneralizedWeightVector A t m →
        tauGeneralizedWord A [i, j] t m = tauGeneralizedWord A [j, i] t m) ∧
    (∀ j : Adjacent n, j.val.val = i.val.val + 1 →
      WordDefined [i, j, i] t → WordDefined [j, i, j] t →
      ∀ m, IsGeneralizedWeightVector A t m →
        tauGeneralizedWord A [i, j, i] t m = tauGeneralizedWord A [j, i, j] t m) := by sorry

end QAlgorithms.Papers.Independent.Support21.P06

end

