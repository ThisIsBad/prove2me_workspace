import Mathlib
import Definitions.Def_LocalDOvS_SUS_susGo
import Definitions.Def_LocalDOvS_SUS_initState
import Definitions.Def_LocalDOvS_SUS_SeqAlg

open scoped NNReal

namespace LocalDOvS.SUS

/-- The corrected shrinking uniform sampling (SUS) algorithm as a sequential algorithm
(Zhang–Zheng–Lavaei, arXiv:2012.02427v2, Algorithm 2, pp.15–16), with inputs `N, σ, ε, δ`, a
rule `pick` choosing the Type-I pair and a rule `tie` breaking a tie in the final comparison.
After a history `h`, its next step is that of `susGo` started from `initState N` with fuel `N`.

**Formalization Note (correction).** Two edits of the printed algorithm: the Type-I test
(line 10) is made once per active-set size, when condition (ii) holds, and `T_max = N²`
(line 2). See `lookStep` and `alphaSUS`. -/
noncomputable def sus (N : ℕ) (σ : ℝ≥0) (ε δ : ℝ)
    (pick : SUSState → (ℕ → ℕ → ℝ) → ℕ × ℕ) (tie : SUSState → (ℕ → ℕ → ℝ) → Bool) :
    SeqAlg :=
  fun h => (susGo N σ ε δ pick tie h N (initState N)).2

end LocalDOvS.SUS
