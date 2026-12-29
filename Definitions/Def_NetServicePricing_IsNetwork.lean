import Mathlib

namespace NetServicePricing

/-- **Network (weighted adjacency matrix).**
Alizamir, Chen, Kim, Manshadi, *Impact of Network Structure on New Service Pricing*, SSRN 3236225, §3.1, p.7: "These weights are assumed to be nonnegative and symmetric, i.e., mij ≥0, and
mij = mji for all i ≠ j. … self-externalities are normalized to zero, i.e., mii = 0 for all i."

A network on `n` consumers is a real `n × n` matrix `M` that is symmetric, entrywise
nonnegative and has zero diagonal.

**Formalization Note** Consumers are indexed by `Fin n` (0-based) instead of `1, …, n`. -/
def IsNetwork {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M.IsSymm ∧ (∀ i j, 0 ≤ M i j) ∧ ∀ i, M i i = 0

end NetServicePricing
