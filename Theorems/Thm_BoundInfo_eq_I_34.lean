import Mathlib
import Definitions.Def_BoundInfo_Horodecki

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Eq. (I.34), arXiv:2607.25838v2, p. 18: for `m ≥ 2`, `r ≥ 1`, `c ∈ {1, 2}`, a word
`d ∈ C_c` lies in `G(C_c)` exactly when it has a zero coordinate, and for the parity-coset filter
(I.31) `A₁ = E_r(L_m)`, `A₂ = B₁ = E_r(C_c)`, `B₂ = E_r(C_{−c})` on `n = mr` copies of the source
(I.1), the strict GGK inequality is equivalent to `(S_c^{(m)} − T_c^{(m)})² > S_{−c}^{(m)} S_0^{(m)}`. -/
theorem eq_I_34 (m r : ℕ) (hm : 2 ≤ m) (hr : 1 ≤ r) (c : ZMod 3) (hc : c = 1 ∨ c = 2)
    (α : ℝ) (h₂ : 2 ≤ α) (h₅ : α ≤ 5) :
    (∀ d ∈ residueClass m c, d ∈ goodSet (residueClass m c) ↔ ∃ i, d i = 0) ∧
    (GGKInequality (horSource α) (m * r) (repeatSet r (residueClass m 0))
        (repeatSet r (residueClass m c)) (repeatSet r (residueClass m c))
        (repeatSet r (residueClass m (-c))) ↔
      ParityCriterion α m r c) := by sorry

end BoundInfo

