import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P60

namespace QAlgorithms.Papers.Independent.Intakethird100.P60

open CategoryTheory

universe u v w x

/-- Proposition 5.3 (PDF pp. 20–21): the chosen companion and conjoint form
a dual pair with the displayed canonical evaluation and coevaluation. -/
theorem base_change_dual_pair {V : Type u} [Category.{v} V]
    (D : DoubleData.{u,v,w,x} V) (hD : DoubleCoherence D) (hFramed : IsFramed D)
    {A B : V} (f : A ⟶ B) :
    (∃ (M : D.H A B) (N : D.H B A),
      Nonempty (Companion D f M) ∧ Nonempty (Conjoint D f N)) ∧
    (∀ (M : D.H A B) (N : D.H B A) (c : Companion D f M) (j : Conjoint D f N),
      IsDualPair D M N (baseCoevaluation D c j) (baseEvaluation D c j)) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P60

