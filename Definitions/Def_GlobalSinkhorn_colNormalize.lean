import Mathlib

open Matrix

namespace GlobalSinkhorn

/-- Column normalization: every entry is divided by the sum of its column.
He, Global Sinkhorn Convergence and Spectral Stability of Matrix Scaling, manuscript (STOC 2027 submission, sha256 b452ef13…34ad), p.3 and p.5.

**Formalization Note.** Lean's total division gives `0` on a zero column. Under the hypotheses
of Theorems 1.1 and 3.1 this never fires: the iterates are `M(w)`, whose column sums
`w j / F(w) j` are positive (p.19). -/
noncomputable def colNormalize {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => M i j / ∑ k, M k j

end GlobalSinkhorn
