import Mathlib
import Definitions.Def_KallMayerSLP_GenConcave_genMean

open MeasureTheory
open scoped Pointwise

namespace WassChanceCvx

/-- **α-concave probability measure.**
Shen, Jiang, arXiv:2111.02486v2, Definition 2, p.5: "A probability measure `ℙ` defined on the
Lebesgue subsets of a convex subset `Ω ⊆ ℝⁿ` is said to be α-concave if for any Borel measurable
sets `A, B ⊆ Ω` and for all `θ ∈ [0, 1]`, `ℙ(θA + (1 − θ)B) ≥ m_α(ℙ(A), ℙ(B); θ)`", where
`θA + (1 − θ)B := {θx + (1 − θ)y : x ∈ A, y ∈ B}` (p.5).

`IsAlphaConcaveMeasure α P` says `P(θA + (1 − θ)B) ≥ m_α(P(A), P(B); θ)` for all measurable
`A, B` and all `θ ∈ [0, 1]`.

`m_α(a, b; θ)` is the published `KallMayerSLP.GenConcave.genMean α θ a b` (Definition 1's mean).

**Formalization Note.** The predicate is meant for probability measures (every statement carries
`IsProbabilityMeasure P`), so the values are compared as real numbers through `toReal`. The sets
`A, B` range over all measurable subsets of the whole space (`Ω` = the space): a measure that is
α-concave on the Borel subsets of a convex `Ω` carrying all of its mass is α-concave on all Borel
sets, since `m_α` is nondecreasing in each argument. The Minkowski combination
`θ • A + (1 - θ) • B` need not be Borel; `P` is evaluated on it as Mathlib's outer measure, which
for this analytic (hence universally measurable) set is its completion measure, i.e. the paper's
"Lebesgue subsets" reading. No measurability side condition and no convexity of `A, B` is
imposed. -/
def IsAlphaConcaveMeasure {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    (α : EReal) (P : Measure E) : Prop :=
  ∀ A B : Set E, MeasurableSet A → MeasurableSet B → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    KallMayerSLP.GenConcave.genMean α θ (P A).toReal (P B).toReal ≤ (P (θ • A + (1 - θ) • B)).toReal

end WassChanceCvx
