import Mathlib

namespace MaxDiagProduct

/-!
# Peak rows

Lavi, *The Maximum Diagonal Product of a Stochastic Matrix of Bounded Rank*, hexagon:2611.00296v1, proof of Lemma 2.1, (2.2), pp. 3–4 (PDF pp. 3–4): for each column `j` choose a row `i(j)`
of `A` attaining `m_j = maxᵢ aᵢⱼ` (repeated choices allowed); row `j` of `B` is row `i(j)` of `A`.

**Formalization Note.** The choice is a function `p : Fin n → Fin n` with `p j = i(j)`. The matrix
`C = B diag(γ₁⁻¹, …, γₙ⁻¹)` of (2.3), with `γ_j` the `j`-th column sum of `B`, is the published
`GlobalSinkhorn.colNormalize B`.
-/

/-- `p` is a choice of maximizing rows: row `p j` attains the maximum of column `j` of `A`. -/
def IsPeakChoice {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → Fin n) : Prop :=
  ∀ j i, A i j ≤ A (p j) j

/-- The matrix `B` of the peak-row construction: row `j` of `B` is row `p j` of `A`. -/
def peakMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j l => A (p j) l

end MaxDiagProduct
