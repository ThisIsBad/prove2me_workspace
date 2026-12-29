import Mathlib
import Definitions.Def_MaxDiagProduct_Filling

namespace MaxDiagProduct

/-- **Proposition 2.3** (rank-sensitive diagonal constraint). Lavi, *The Maximum Diagonal Product of a Stochastic Matrix of Bounded Rank*, hexagon:2611.00296v1, Proposition 2.3, (2.7), p. 4
(PDF p. 4).

Let `C` be a column-stochastic `n × n` matrix of rank at most `k` with
`c_ij ≤ c_jj` for all `i, j`. With `x_j = c_jj`, `∑ⱼ h(x_j) ≤ k`.

**Formalization Note.** `Matrix.colStochastic` includes entrywise nonnegativity. The printed statement
puts no condition on `k` beyond `rank C ≤ k`, so `k` is any natural number here; the range
`1 ≤ k ≤ n` of p. 1 is included. -/
theorem proposition_2_3 {n k : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hrank : C.rank ≤ k) (hcap : ∀ i j, C i j ≤ C j j) :
    ∑ j, fillH (C j j) ≤ (k : ℝ) := by sorry

end MaxDiagProduct

