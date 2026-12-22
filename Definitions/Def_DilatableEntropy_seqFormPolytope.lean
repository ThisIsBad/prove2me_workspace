import Mathlib
import Definitions.Def_DilatableEntropy_SeqDecisionProblem

namespace DilatableEntropy

/-- The **sequence-form polytope** `Q` of a sequential decision problem (Farina, Kroer, Sandholm, *Better Regularization for Sequential Decision Spaces*, arXiv:2105.12954v2, §4, eq. (4),
pp.7–8): the set of vectors `x ∈ ℝ^{|Σ|}_{≥0}` with
`x_∅ = 1` and `∑_{a ∈ A_j} x_{ja} = x_{p_j}` for every `j ∈ J`. -/
def seqFormPolytope (P : SeqDecisionProblem) : Set (Seq P → ℝ) :=
  {x | (∀ σ, 0 ≤ x σ) ∧ x none = 1 ∧ ∀ j : P.J, ∑ a : P.A j, x (some ⟨j, a⟩) = x (P.parent j)}

end DilatableEntropy
