import Mathlib
import Definitions.Def_ScaleInvRM_Basic

namespace ScaleInvRM

/-- Fact 2.2 (Zhang, Anagnostides and Sandholm, arXiv:2510.04407v3, Fact 2.2, p. 4 (PDF 6)).
In any zero-sum game, `Reg_X(T) + Reg_Y(T) ≥ 0` (simultaneous setup, any strategies in `X`, `Y`).

**Formalization Note.** `X`, `Y` nonempty convex compact (Section 2); `u_X(t) = A y(t)`,
`u_Y(t) = −Aᵀ x(t)`; every horizon `T` (at `T = 0` both regrets are `0`). -/
theorem fact_2_2 {m n : Type} [Fintype m] [Fintype n]
    (X : Set (m → ℝ)) (Y : Set (n → ℝ))
    (hXc : Convex ℝ X) (hXk : IsCompact X) (hXn : X.Nonempty)
    (hYc : Convex ℝ Y) (hYk : IsCompact Y) (hYn : Y.Nonempty)
    (A : Matrix m n ℝ) (x : ℕ → m → ℝ) (y : ℕ → n → ℝ) (T : ℕ)
    (hx : ∀ t ∈ Finset.Icc 1 T, x t ∈ X) (hy : ∀ t ∈ Finset.Icc 1 T, y t ∈ Y) :
    0 ≤ regret X x (fun t => A.mulVec (y t)) T +
      regret Y y (fun t => -(A.transpose.mulVec (x t))) T := by sorry

end ScaleInvRM

