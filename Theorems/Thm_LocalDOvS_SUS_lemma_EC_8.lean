import Mathlib
import Definitions.Def_LocalDOvS_SUS_susState

open scoped NNReal

namespace LocalDOvS.SUS

/-- **Lemma EC.8, p.ec14** (Zhang–Zheng–Lavaei, arXiv:2012.02427v2), for the corrected bounds
`x_{L,k}`, `x_{U,k}` (see `typeIUpdate`). For every iteration `k` of the corrected shrinking
uniform sampling algorithm,
`min S_k − d_k ≤ x_{L,k} ≤ min S_k` and `max S_k ≤ x_{U,k} ≤ max S_k + d_k`.
The statement is deterministic: it holds for the state reached after any history `h` (in
particular along every run on every tape), for every pick and tie rule.

**Formalization Note.** `min S_k = x0`, `max S_k = x0 + (M − 1)·s`, `d_k = s`; the
inequalities are in `ℤ`, so there is no truncated subtraction. -/
theorem lemma_EC_8 (N : ℕ) (hN : 2 ≤ N) (σ : ℝ≥0) (ε δ : ℝ)
    (pick : SUSState → (ℕ → ℕ → ℝ) → ℕ × ℕ) (tie : SUSState → (ℕ → ℕ → ℝ) → Bool)
    (h : List (ℕ × ℝ)) :
    let st := susState N σ ε δ pick tie h
    ((st.x0 : ℤ) - st.s ≤ st.xL ∧ (st.xL : ℤ) ≤ st.x0) ∧
    ((st.x0 : ℤ) + ((st.M : ℤ) - 1) * st.s ≤ st.xU ∧
      (st.xU : ℤ) ≤ st.x0 + ((st.M : ℤ) - 1) * st.s + st.s) := by sorry

end LocalDOvS.SUS

