import Mathlib
open MeasureTheory

namespace SumDiffExponents

/-! Finitely valued random variables and their Shannon entropy (Tomar, *Certified upper bounds for two sum-difference exponents*, hexagon:2611.00469v1, Section 2, p. 3). -/

/-- `X` is a random variable with finitely many values (Tomar, *Certified upper bounds for two sum-difference exponents*, hexagon:2611.00469v1, Section 2, p. 3): its range is finite and each
event `{X = s}` is measurable.

**Formalization Note.** No σ-algebra on the target `S` is needed. For a finite range, measurability of the events
`{X = s}` is measurability of `X` for every σ-algebra on `S`. -/
def IsFinitelyValued {Ω S : Type*} [MeasurableSpace Ω] (X : Ω → S) : Prop :=
  (Set.range X).Finite ∧ ∀ s : S, MeasurableSet (X ⁻¹' {s})

/-- The Shannon entropy `H(X) = −∑_s P(X = s) log P(X = s)`, with the natural logarithm and `0 log 0 = 0`
(Tomar, *Certified upper bounds for two sum-difference exponents*, hexagon:2611.00469v1, Section 2, p. 3). The joint entropy `H(X, Y)` is the entropy of `fun ω => (X ω, Y ω)`.

**Formalization Note.** `Real.negMulLog p = −p log p`, and `∑ᶠ` is a sum over the finitely many values with
nonzero term. The definition is used only for finitely valued `X` and a probability measure `μ`. -/
noncomputable def entropy {Ω S : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → S) : ℝ :=
  ∑ᶠ s : S, Real.negMulLog (μ.real (X ⁻¹' {s}))

end SumDiffExponents
