import Mathlib

namespace MaxDiagProduct

/-- **Diagonal product** `d_σ(A) = ∏ᵢ a_{i,σ(i)}` of a square matrix along a permutation.
Lavi, *The Maximum Diagonal Product of a Stochastic Matrix of Bounded Rank*, hexagon:2611.00296v1, (1.1), p. 1 (PDF p. 1).

**Formalization Note.** Rows and columns are indexed by `Fin n` (the paper's `i ∈ [n]` is `i - 1`).
The paper's `d(A) = ∏ᵢ a_{ii}` (Section 2, p. 3) is `diagProd A 1`, with `1` the identity
permutation. -/
def diagProd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∏ i, A i (σ i)

end MaxDiagProduct
