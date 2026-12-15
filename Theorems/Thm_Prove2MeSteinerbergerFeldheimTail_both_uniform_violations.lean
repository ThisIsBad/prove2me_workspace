import Definitions.Def_Prove2MeSteinerbergerFeldheimTail

open Prove2MeSteinerbergerFeldheimTail

open scoped BigOperators

theorem Prove2MeSteinerbergerFeldheimTail.both_uniform_violations :
    MeasureTheory.IsProbabilityMeasure law ∧
    MeasureTheory.Integrable (fun x : ℝ => x) law ∧
    (∀ z : ℝ, 0 ≤ z → (law (Set.Ioi z)).toReal=Real.exp (-z-z^2/200)) ∧
    ∃ m : ℝ, 0 < m ∧ law (Set.Iic m)=1/2 ∧
      ∀ z : ℝ, 0 < z → 0 < denominator z ∧
      ratio z < 2*Real.log 2*z/m ∧ ratio z < 2*z/mean := by sorry

