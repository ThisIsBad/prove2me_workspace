import Mathlib
import Definitions.Def_BadLocalMin_Smooth_Model

namespace BadLocalMin.Smooth

/-- §6.2, eqs. (34)–(42), pp. 21–23. A configuration Θ satisfying (19a)–(19e) whose last
hidden layer obeys (32) (at h = H, where the sign factor is 1) is a local minimum of E for the
output data Y = σ(a) · 1 − ΔY, provided ΔY satisfies (23a). -/
theorem local_min_eq_34_42 (H N : ℕ) (d : ℕ → ℕ) (σ : ℝ → ℝ) (X : Fin (d 0) → Fin N → ℝ)
    (a : ℝ) (hH : 1 ≤ H) (hdH : 1 ≤ d H) (dY : Fin (d (H + 1)) → Fin N → ℝ)
    (hdY : ∀ i, ∑ n, dY i n = 0) (θ : Params d H)
    (h19ad : Constr19ad σ a θ) (h19e : Constr19e θ)
    (h32 : ∃ δH γH : ℝ, 0 < δH ∧ 0 < γH ∧
      ∀ θ' ∈ Metric.ball θ δH, ∀ (i : Fin (d (H + 1))) (j : Fin (d H)),
        γH * ∑ n, (post σ X θ' H le_rfl j n - post σ X (tilde θ θ') H le_rfl j n) ^ 2 ≤
          ∑ n, dY i n * (post σ X θ' H le_rfl j n - post σ X (tilde θ θ') H le_rfl j n)) :
    IsLocalMin (loss σ X (fun i n => σ a - dY i n)) θ := by sorry

end BadLocalMin.Smooth

