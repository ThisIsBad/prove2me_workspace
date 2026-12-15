import Definitions.Def_QAlgorithms_Papers_Independent_Advance50_P41

noncomputable section

namespace QAlgorithms.Papers.Independent.Advance50.P41

open Filter

open scoped Topology BigOperators Matrix ComplexConjugate

attribute [local instance] Classical.propDecidable Classical.decEq

variable {X A C : Type} [Fintype A] [Fintype C]

/-- Definition 2 and its following paragraph, PDF p.2: canonical orthogonal
irreducible decomposition, probability identities, and uniqueness up to
bijective relabeling of occupied components. -/
theorem irreducible_decomposition [Countable X] (s : ProductPureSource X A C) (hs : s.Valid) :
    s.IsDecomposition s.label ∧
    (∀ y : IrreducibleLabel s, 0 < s.componentProbability y ∧
      HasSum (fun x : {x // s.label x = y} => s.conditionalProbability y x.val) 1) ∧
    HasSum s.componentProbability 1 ∧
    (∀ x, s.componentProbability (s.label x) *
      s.conditionalProbability (s.label x) x = s.law.weight x) ∧
    (∀ (Y : Type) (h : X → Y), s.IsDecomposition h →
      ∃ e : IrreducibleLabel s ≃ Y, ∀ x, e (s.label x) = h x) := by sorry

end QAlgorithms.Papers.Independent.Advance50.P41

end

