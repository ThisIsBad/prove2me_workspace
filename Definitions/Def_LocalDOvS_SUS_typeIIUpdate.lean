import Mathlib
import Definitions.Def_LocalDOvS_SUS_SUSState

namespace LocalDOvS.SUS

/-- The Type-II Operation (Zhang–Zheng–Lavaei, arXiv:2012.02427v2, Algorithm 2, lines 17–19,
p.15): `s ← 2s` and `S ← {x_min, x_min + s, …, x_min + k s}` with the new `s`,
`x_min = min S` and `k = ⌈|S|/2⌉ − 1`; i.e. the new active set has `⌈M/2⌉` points.

**Formalization Note.** `⌈M/2⌉` is `(M + 1) / 2` in natural-number division. The bounds
`x_L`, `x_U` are unchanged (p.ec14). -/
def typeIIUpdate (st : SUSState) : SUSState :=
  { st with k := st.k + 1, s := 2 * st.s, M := (st.M + 1) / 2 }

end LocalDOvS.SUS
