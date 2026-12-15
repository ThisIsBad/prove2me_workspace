import Mathlib
import Definitions.Def_LocalDOvS_SUS_susGo
import Definitions.Def_LocalDOvS_SUS_initState

open scoped NNReal

namespace LocalDOvS.SUS

/-- The state of the iteration in progress of the corrected shrinking uniform sampling
algorithm after history `h` (Zhang–Zheng–Lavaei, arXiv:2012.02427v2, `S_k`, `d_k`, `x_{L,k}`,
`x_{U,k}` of p.ec14): along a run, `susState … (histAt (sus …) ω t)` is the state `(S_k, d_k,
x_{L,k}, x_{U,k})` of the iteration `k` in progress at time `t`, or the final state. -/
noncomputable def susState (N : ℕ) (σ : ℝ≥0) (ε δ : ℝ)
    (pick : SUSState → (ℕ → ℕ → ℝ) → ℕ × ℕ) (tie : SUSState → (ℕ → ℕ → ℝ) → Bool)
    (h : List (ℕ × ℝ)) : SUSState :=
  (susGo N σ ε δ pick tie h N (initState N)).1

end LocalDOvS.SUS
