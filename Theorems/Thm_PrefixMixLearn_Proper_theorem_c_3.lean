import Mathlib
import Definitions.Def_PrefixMixLearn_Proper_Laws

namespace PrefixMixLearn.Proper

/-- Theorem C.3 (linear control on a typical trajectory): for full-support laws `P, M` on
`{0,1}^T` with every next-bit mean `M(1 | h)` in `[α, 1 − α]`, if `η = d_TV(P, M) ≤ 1/32` then the
event `Σ_i (p_i(X) − m_i(X))² ≤ (1024/α) η²` has `M`-probability at least `3/4` and
`P`-probability at least `3/4 − η`. -/
theorem theorem_c_3 (T : ℕ) (hT : 1 ≤ T) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (P M : Cube T → ℝ) (hP : IsLaw P) (hPf : FullSupport P) (hM : IsLaw M)
    (hMf : FullSupport M)
    (hMbal : ∀ (x : Cube T) (i : Fin T), α ≤ condOne M x i ∧ condOne M x i ≤ 1 - α)
    (hη : tv P M ≤ 1 / 32) :
    3 / 4 ≤ massOf M {x | ∑ i, (condOne P x i - condOne M x i) ^ 2 ≤ 1024 / α * tv P M ^ 2} ∧
      3 / 4 - tv P M ≤
        massOf P {x | ∑ i, (condOne P x i - condOne M x i) ^ 2 ≤ 1024 / α * tv P M ^ 2} := by sorry

end PrefixMixLearn.Proper

