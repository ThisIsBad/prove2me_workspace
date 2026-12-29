import Mathlib
import Definitions.Def_MaxDiagProduct_diagProd

namespace MaxDiagProduct

/-- **Lemma 2.1** (peak-row reduction). Lavi, *The Maximum Diagonal Product of a Stochastic Matrix of Bounded Rank*, hexagon:2611.00296v1, Lemma 2.1, (2.1), p. 3 (PDF p. 3).

If `A` is row stochastic with positive main diagonal, there is a column-stochastic `C` with
`rank C ≤ rank A`, `c_ij ≤ c_jj` for all `i, j`, and `d(C) ≥ d(A)`.

**Formalization Note.** `Matrix.rowStochastic` and `Matrix.colStochastic` include entrywise
nonnegativity. `d(A)` is `diagProd A 1`. The empty matrix (`n = 0`) is allowed; the statement is
trivial there. -/
theorem lemma_2_1 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ Matrix.rowStochastic ℝ (Fin n)) (hdiag : ∀ i, 0 < A i i) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ, C ∈ Matrix.colStochastic ℝ (Fin n) ∧
      C.rank ≤ A.rank ∧ (∀ i j, C i j ≤ C j j) ∧ diagProd A 1 ≤ diagProd C 1 := by sorry

end MaxDiagProduct

