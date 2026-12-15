import Mathlib

namespace SpectralSparsify.Sampling

/-- Independent Bernoulli selection of the elements of a finite set `E`: each `e ∈ E` is kept
independently with probability `p e`. The outcome is the set `T ⊆ E` of kept elements, and its
probability is `Pr[T] = ∏_{e ∈ T} p e · ∏_{e ∈ E \ T} (1 - p e)`. -/
def outcomeProb {α : Type*} [DecidableEq α] (E : Finset α) (p : α → ℝ) (T : Finset α) : ℝ :=
  (∏ e ∈ T, p e) * ∏ e ∈ E \ T, (1 - p e)

open scoped Classical in
/-- The probability `Pr[P] = ∑_{T ⊆ E, P T} Pr[T]` of an event `P` (a property of the outcome `T`)
under independent Bernoulli selection from `E` with probabilities `p`. -/
noncomputable def prob {α : Type*} [DecidableEq α] (E : Finset α) (p : α → ℝ)
    (P : Finset α → Prop) : ℝ :=
  ∑ T ∈ E.powerset, if P T then outcomeProb E p T else 0

/-- The expectation `E[X] = ∑_{T ⊆ E} Pr[T] · X(T)` of a real random variable `X` (a function of
the outcome `T`) under independent Bernoulli selection from `E` with probabilities `p`. -/
noncomputable def expect {α : Type*} [DecidableEq α] (E : Finset α) (p : α → ℝ)
    (X : Finset α → ℝ) : ℝ :=
  ∑ T ∈ E.powerset, outcomeProb E p T * X T

end SpectralSparsify.Sampling
