import Mathlib

namespace MaxDiagProduct

/-!
# Products of the row sums and of the column sums

Lavi, *The Maximum Diagonal Product of a Stochastic Matrix of Bounded Rank*, hexagon:2611.00296v1, (1.5), p. 2 (PDF p. 2).
-/

/-- `R(A) = ∏ᵢ rᵢ`, the product of the row sums `rᵢ = ∑ⱼ aᵢⱼ` of `A` ((1.5), p. 2). -/
def rowSumProd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∏ i, ∑ j, A i j

/-- `C(A) = ∏ⱼ cⱼ`, the product of the column sums `cⱼ = ∑ᵢ aᵢⱼ` of `A` ((1.5), p. 2). -/
def colSumProd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∏ j, ∑ i, A i j

end MaxDiagProduct
