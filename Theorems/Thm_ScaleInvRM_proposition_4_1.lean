import Mathlib
import Definitions.Def_ScaleInvRM_AdOGD

namespace ScaleInvRM

/-- Proposition 4.1 (Zhang, Anagnostides and Sandholm, arXiv:2510.04407v3, Proposition 4.1, p. 9 (PDF 11)).
Unconstrained optimistic GD on `ℝ^d` with step `η > 0`, `x̃(1) = 0`, `x(t) = x̃(t) + η m(t)`,
`x̃(t+1) = x̃(t) + η u(t)`, satisfies, for every comparator `x* ∈ ℝ^d`, all utilities and predictions and
every `T`:
`∑_{t=1}^T ⟨u(t), x* − x(t)⟩ ≤ ‖x*‖₂²/(2η) + η ∑_{t=1}^T ‖u(t) − m(t)‖₂² − (1/(2η)) ∑_{t=1}^T ‖x(t) − x̃(t)‖₂²`.

**Formalization Note.** The printed initialization `x̃(0) = 0` is read as `x̃(1) = 0` (rounds are
`t = 1, …, T`; eq. (6) initializes GD at `x(1) = 0`). `ℝ^d` is `ι → ℝ` for a finite type `ι`. -/
theorem proposition_4_1 {ι : Type} [Fintype ι] (η : ℝ) (hη : 0 < η) (m u xt x : ℕ → ι → ℝ)
    (h : IsUnconstrainedOGDRun η m u xt x) (xs : ι → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, dot (u t) (xs - x t) ≤
      l2 xs ^ 2 / (2 * η) + η * ∑ t ∈ Finset.Icc 1 T, l2 (u t - m t) ^ 2 -
        (1 / (2 * η)) * ∑ t ∈ Finset.Icc 1 T, l2 (x t - xt t) ^ 2 := by sorry

end ScaleInvRM

