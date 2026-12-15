import Mathlib
import Definitions.Def_LocalDOvS_SUS_SeqAlg
import Definitions.Def_LocalDOvS_SUS_ptVals

namespace LocalDOvS.SUS

/-- The history of a run of algorithm `A` on tape `ω` after `t` steps (Zhang–Zheng–Lavaei,
arXiv:2012.02427v2, §2.2, p.10). If `A` asks to simulate `x`, the next unread tape entry of `x`,
`ω (x, c)` with `c` the number of earlier simulations of `x`, is appended; once `A` stops, the
history no longer changes.

**Formalization Note.** Reading the tape this way makes the `j`-th simulation of `x` equal to
`ω (x, j)` whatever the order of the queries, which is the paper's "independent copy" model. -/
def histAt (A : SeqAlg) (ω : ℕ × ℕ → ℝ) : ℕ → List (ℕ × ℝ)
  | 0 => []
  | t + 1 =>
    match A (histAt A ω t) with
    | .sample x => histAt A ω t ++ [(x, ω (x, (ptVals (histAt A ω t) x).length))]
    | .stop _ => histAt A ω t

end LocalDOvS.SUS
