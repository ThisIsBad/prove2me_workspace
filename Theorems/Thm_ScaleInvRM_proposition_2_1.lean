import Mathlib
import Definitions.Def_ScaleInvRM_Basic

namespace ScaleInvRM

/-- Proposition 2.1 (Zhang, Anagnostides and Sandholm, arXiv:2510.04407v3, Proposition 2.1, p. 4 (PDF 6)).
After `T ≥ 1` rounds of the simultaneous setup of the zero-sum game `max_{x ∈ X} min_{y ∈ Y} xᵀAy`
(`u_X(t) = A y(t)`, `u_Y(t) = −Aᵀ x(t)`), the average profile `(x̄(T), ȳ(T))` has duality gap
**equal** to `(Reg_X(T) + Reg_Y(T))/T`.

**Formalization Note.** `X`, `Y` are nonempty convex compact sets (Section 2, p. 3); the strategies of
rounds `1, …, T` lie in them. Vectors are `m → ℝ`, `n → ℝ` with Euclidean `dot`. -/
theorem proposition_2_1 {m n : Type} [Fintype m] [Fintype n]
    (X : Set (m → ℝ)) (Y : Set (n → ℝ))
    (hXc : Convex ℝ X) (hXk : IsCompact X) (hXn : X.Nonempty)
    (hYc : Convex ℝ Y) (hYk : IsCompact Y) (hYn : Y.Nonempty)
    (A : Matrix m n ℝ) (x : ℕ → m → ℝ) (y : ℕ → n → ℝ) (T : ℕ) (hT : 1 ≤ T)
    (hx : ∀ t ∈ Finset.Icc 1 T, x t ∈ X) (hy : ∀ t ∈ Finset.Icc 1 T, y t ∈ Y) :
    dualityGap X Y A (avgIterate x T) (avgIterate y T) =
      (1 / (T : ℝ)) * (regret X x (fun t => A.mulVec (y t)) T +
        regret Y y (fun t => -(A.transpose.mulVec (x t))) T) := by sorry

end ScaleInvRM

