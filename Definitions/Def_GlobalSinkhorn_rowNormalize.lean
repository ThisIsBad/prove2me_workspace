import Mathlib

open Matrix

namespace GlobalSinkhorn

/-- Row normalization: every entry is divided by the sum of its row.
He, Global Sinkhorn Convergence and Spectral Stability of Matrix Scaling, manuscript (STOC 2027 submission, sha256 b452ef13…34ad), p.3 and p.5.

**Formalization Note.** Lean's total division gives `0` on a zero row. Under the hypotheses of
Theorems 1.1 and 3.1 this never fires: the row sums met are `(S F(w)) i / (S w) i > 0` (p.19). -/
noncomputable def rowNormalize {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => M i j / ∑ k, M i k

end GlobalSinkhorn
