import Mathlib
import Definitions.Def_ChvatalSankoff_Constant

set_option autoImplicit false

namespace ChvatalSankoff

/-- **Existence of `γ₂`** (Tomar, Certified upper bounds for the Chvátal–Sankoff constant, hexagon:2611.00467v1, Section 1, p. 1). The expected lengths are superadditive,
`E L_{m+n} ≥ E L_m + E L_n`; the sequence `E L_n / n` converges and its limit is `γ₂`; and the limit
is also the supremum of `E L_n / n`.

**Formalization Note.** `gamma2` is defined by `limUnder`, so convergence is stated as convergence to
`gamma2`. The supremum is taken over `n ≥ 1` and stated as a least upper bound, which includes that
the set of values is bounded above. -/
theorem gamma2_limit :
    (∀ m n : ℕ, expectedLCS m + expectedLCS n ≤ expectedLCS (m + n)) ∧
    Filter.Tendsto (fun n : ℕ => expectedLCS n / (n : ℝ)) Filter.atTop (nhds gamma2) ∧
    IsLUB {t : ℝ | ∃ n : ℕ, 1 ≤ n ∧ t = expectedLCS n / (n : ℝ)} gamma2 := by sorry

end ChvatalSankoff

