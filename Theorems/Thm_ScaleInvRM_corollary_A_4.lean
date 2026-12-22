import Mathlib
import Definitions.Def_ScaleInvRM_AdOGD

namespace ScaleInvRM

/-- Corollary A.4 (Zhang, Anagnostides and Sandholm, arXiv:2510.04407v3, Corollary A.4 (bounded second-order path length for AdOGD), p. 24 (PDF 26)).
In the setting of Corollary A.2,
`(∑_{t=1}^T ‖x(t) − x̃(t)‖₂² + ∑_{t=1}^T ‖x(t) − x̃(t+1)‖₂²) + (∑_{t=1}^T ‖y(t) − ỹ(t)‖₂² + ∑_{t=1}^T ‖y(t) − ỹ(t+1)‖₂²) = O_T(1)`.

**Formalization Note.** `O_T(1)` (p. 24: constants that do not depend on `T`) is `∃ C, ∀ T ≥ 1, … ≤ C`
with `C` chosen after the game and the run (the sum is nonnegative). -/
theorem corollary_A_4 {m n : Type} [Fintype m] [Fintype n]
    (X : Set (m → ℝ)) (Y : Set (n → ℝ))
    (hXc : Convex ℝ X) (hXk : IsCompact X) (hXn : X.Nonempty)
    (hYc : Convex ℝ Y) (hYk : IsCompact Y) (hYn : Y.Nonempty)
    (A : Matrix m n ℝ) (ηX ηY : ℝ) (hηX : 0 < ηX) (hηY : 0 < ηY)
    (xt x : ℕ → m → ℝ) (yt y : ℕ → n → ℝ) (h : IsAdOGDSelfPlay X Y A ηX ηY xt x yt y)
    (hδX : 0 < l2 (A.mulVec (y 1))) (hδY : 0 < l2 (-(A.transpose.mulVec (x 1)))) :
    ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T →
      (∑ t ∈ Finset.Icc 1 T, l2 (x t - xt t) ^ 2 + ∑ t ∈ Finset.Icc 1 T, l2 (x t - xt (t + 1)) ^ 2) +
        (∑ t ∈ Finset.Icc 1 T, l2 (y t - yt t) ^ 2 +
          ∑ t ∈ Finset.Icc 1 T, l2 (y t - yt (t + 1)) ^ 2) ≤ C := by sorry

end ScaleInvRM

