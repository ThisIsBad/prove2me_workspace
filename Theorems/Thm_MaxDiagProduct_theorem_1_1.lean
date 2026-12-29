import Mathlib
import Definitions.Def_MaxDiagProduct_diagProd
import Definitions.Def_MaxDiagProduct_MarginProducts
import Definitions.Def_MaxDiagProduct_Balanced
import Definitions.Def_MaxDiagProduct_HasForm
import Definitions.Def_GlobalSinkhorn_rowNormalize
import Definitions.Def_GlobalSinkhorn_colNormalize

namespace MaxDiagProduct

/-- **Theorem 1.1** (sharp diagonal product bound under a rank constraint, with all equality
cases). Lavi, *The Maximum Diagonal Product of a Stochastic Matrix of Bounded Rank*, hexagon:2611.00296v1, Theorem 1.1, p. 2 (PDF p. 2).

Let `1 ≤ k ≤ n`, `σ ∈ S_n`, and let `A` be a nonnegative `n × n` matrix with `rank A ≤ k`.
1. If `A` is row or column stochastic, then `d_σ(A) ≤ D_{n,k}`, with equality iff
   `A = Pᵀ J_{n,k} P Π_σ` for a permutation matrix `P`; every matrix of this form has rank `k`.
2. `d_σ(A) ≤ D_{n,k} min(R(A), C(A))`. A zero row or column gives equality. If every row and column
   sum is positive: for `R(A) < C(A)`, equality holds iff `A^r` has form (1.4); for `C(A) < R(A)`,
   iff `A^c` has it; for `R(A) = C(A)`, iff both have it, and then either condition implies the
   other.

**Formalization Note.** `Matrix.rowStochastic`/`Matrix.colStochastic` are the nonnegative matrices
with row/column sums one. `A^r` and `A^c` of (1.7) are the published `GlobalSinkhorn.rowNormalize A`
(entry `aᵢⱼ / rᵢ`) and `GlobalSinkhorn.colNormalize A` (entry `aᵢⱼ / cⱼ`), used only when every row
and column sum is positive. The page's `R(A) = C(A) > 0` is `R(A) = C(A)` here, since positive sums
have a positive product. -/
theorem theorem_1_1 {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (hrank : A.rank ≤ k) :
    -- Part 1: the stochastic bound, its equality cases, and the rank of the extremal matrices
    ((A ∈ Matrix.rowStochastic ℝ (Fin n) ∨ A ∈ Matrix.colStochastic ℝ (Fin n)) →
      diagProd A σ ≤ balancedD n k ∧
      (diagProd A σ = balancedD n k ↔ HasForm (balancedJ n k hk) σ A)) ∧
    (∀ M : Matrix (Fin n) (Fin n) ℝ, HasForm (balancedJ n k hk) σ M → M.rank = k) ∧
    -- Part 2: the homogeneous bound (1.6)
    diagProd A σ ≤ balancedD n k * min (rowSumProd A) (colSumProd A) ∧
    -- a zero row or a zero column gives equality
    (((∃ i, ∀ j, A i j = 0) ∨ (∃ j, ∀ i, A i j = 0)) →
      diagProd A σ = balancedD n k * min (rowSumProd A) (colSumProd A)) ∧
    -- equality cases when every row sum and every column sum is positive
    ((∀ i, 0 < ∑ j, A i j) → (∀ j, 0 < ∑ i, A i j) →
      (rowSumProd A < colSumProd A →
        (diagProd A σ = balancedD n k * min (rowSumProd A) (colSumProd A) ↔
          HasForm (balancedJ n k hk) σ (GlobalSinkhorn.rowNormalize A))) ∧
      (colSumProd A < rowSumProd A →
        (diagProd A σ = balancedD n k * min (rowSumProd A) (colSumProd A) ↔
          HasForm (balancedJ n k hk) σ (GlobalSinkhorn.colNormalize A))) ∧
      (rowSumProd A = colSumProd A →
        (diagProd A σ = balancedD n k * min (rowSumProd A) (colSumProd A) ↔
          HasForm (balancedJ n k hk) σ (GlobalSinkhorn.rowNormalize A) ∧
          HasForm (balancedJ n k hk) σ (GlobalSinkhorn.colNormalize A)) ∧
        (HasForm (balancedJ n k hk) σ (GlobalSinkhorn.rowNormalize A) ↔
          HasForm (balancedJ n k hk) σ (GlobalSinkhorn.colNormalize A)))) := by sorry

end MaxDiagProduct

