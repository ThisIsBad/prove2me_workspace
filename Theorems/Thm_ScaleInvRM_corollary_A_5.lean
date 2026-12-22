import Mathlib
import Definitions.Def_ScaleInvRM_AdOGD

namespace ScaleInvRM

/-- Corollary A.5 (Zhang, Anagnostides and Sandholm, arXiv:2510.04407v3, Corollary A.5 (iterate convergence for AdOGD), p. 24 (PDF 26)).
In the setting of Corollary A.2, after `T` iterations there is a round `t ≤ T` whose profile
`(x(t), y(t))` has duality gap `O_T(T^(−1/2))`.

**Formalization Note.** `O_T(T^(−1/2))` is `∃ C, ∀ T ≥ 1, ∃ t ∈ [1, T], gap ≤ C/√T` with `C` chosen
after the game and the run, before `T`. -/
theorem corollary_A_5 {m n : Type} [Fintype m] [Fintype n]
    (X : Set (m → ℝ)) (Y : Set (n → ℝ))
    (hXc : Convex ℝ X) (hXk : IsCompact X) (hXn : X.Nonempty)
    (hYc : Convex ℝ Y) (hYk : IsCompact Y) (hYn : Y.Nonempty)
    (A : Matrix m n ℝ) (ηX ηY : ℝ) (hηX : 0 < ηX) (hηY : 0 < ηY)
    (xt x : ℕ → m → ℝ) (yt y : ℕ → n → ℝ) (h : IsAdOGDSelfPlay X Y A ηX ηY xt x yt y)
    (hδX : 0 < l2 (A.mulVec (y 1))) (hδY : 0 < l2 (-(A.transpose.mulVec (x 1)))) :
    ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T → ∃ t : ℕ, 1 ≤ t ∧ t ≤ T ∧
      dualityGap X Y A (x t) (y t) ≤ C / Real.sqrt T := by sorry

end ScaleInvRM

