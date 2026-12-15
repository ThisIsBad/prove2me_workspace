import Definitions.Def_QAlgorithms_Papers_Independent_Advance50_P41

noncomputable section

namespace QAlgorithms.Papers.Independent.Advance50.P41

open Filter

open scoped Topology BigOperators Matrix ComplexConjugate

attribute [local instance] Classical.propDecidable Classical.decEq

variable {X A C : Type} [Fintype A] [Fintype C]

/-- Equation (3) and source equivalence, PDF p.2: a source-independent local
isometry records canonical Y and a CPTP local operation reverses it on every
supported letter. No inverse identity on arbitrary ACY states is asserted. -/
theorem label_isometry [Countable X] (s : ProductPureSource X A C) (hs : s.Valid) :
    ∃ m : ℕ, ∃ e : IrreducibleLabel s ≃ Fin (m + 1),
    ∃ V : Matrix ((A × C) × Fin (m + 1)) (A × C) ℂ,
    ∃ R : Superop ((A × C) × Fin (m + 1)) (A × C),
      Accepted.IsIso V ∧ IsChannel R ∧
      (∀ x, WithLp.toLp 2 (V.mulVec (WithLp.ofLp (s.joint x))) =
        tensorVec (s.joint x) (ket (e (s.label x)))) ∧
      (∀ x, R (conjSuperop V (pureDensity (s.joint x))) = pureDensity (s.joint x)) := by sorry

end QAlgorithms.Papers.Independent.Advance50.P41

end

