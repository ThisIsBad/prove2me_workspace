import Mathlib
import Definitions.Def_StochAutoreg_majF
import Definitions.Def_StochAutoreg_AmpData
import Definitions.Def_StochAutoreg_klBernE

namespace StochAutoreg

/-- **Majority amplification, Eq. (7.1).** `F_J'(0) = J binom(J-1, (J-1)/2) 2^{-(J-1)} ∼ √(2J/π)`, so an odd `J` with `F_J'(0) ≥ 200` exists. For
such `J` and all small `ε > 0`, `KL(1/2 + h‖1/2) = ε` has a unique solution `h_ε ∈ (0, 1/4)`, and there are positive `t_G, t_H` with
`F_J(t_G) = 1/2 + 8√ε`, `F_J(t_H) = 1/2 + h_ε`, `KL(1/2 ± t_G‖1/2), KL(1/2 ± t_H‖1/2) ≤ ε/100`.
Doron-Arad–Mehalel–Mossel, *Stochastic Autoregressive Learning*, arXiv:2608.07224, §7, Eq. (7.1), pp.14–15.

**Formalization Note.** `∼` is the limit of the ratio along the odd integers `J = 2k+1`. -/
theorem eq_7_1 :
    (∀ J : ℕ, Odd J → deriv (majF J) 0 =
      (J : ℝ) * ((J - 1).choose ((J - 1) / 2) : ℝ) * (2 : ℝ)⁻¹ ^ (J - 1)) ∧
    Filter.Tendsto (fun k : ℕ => deriv (majF (2 * k + 1)) 0 /
      Real.sqrt (2 * (2 * (k : ℝ) + 1) / Real.pi)) Filter.atTop (nhds 1) ∧
    (∃ J : ℕ, Odd J ∧ 200 ≤ deriv (majF J) 0) ∧
    ∀ J : ℕ, Odd J → 200 ≤ deriv (majF J) 0 →
      ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
        ∃ h tG tH : ℝ, AmpData J ε h tG tH ∧
          ∀ h' : ℝ, 0 < h' → h' < 1 / 4 →
            klBernE (1 / 2 + h') (1 / 2) = ENNReal.ofReal ε → h' = h := by sorry

end StochAutoreg

