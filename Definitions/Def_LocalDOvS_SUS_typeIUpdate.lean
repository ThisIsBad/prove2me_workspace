import Mathlib
import Definitions.Def_LocalDOvS_SUS_SUSState

namespace LocalDOvS.SUS

/-- The Type-I Operation for the pair `x = x0 + j·s`, `y = x0 + l·s` of the active set
(Zhang–Zheng–Lavaei, arXiv:2012.02427v2, Algorithm 2, lines 11–16, p.15, and the bounds of
p.ec14, corrected):

* if `x < y` (`j < l`), remove every `z ∈ S` with `z ≥ y`, and set `x_U := y`;
* otherwise, remove every `z ∈ S` with `z ≤ y`, and set `x_L := y`.

**Formalization Note (correction of p.ec14).** The paper sets `x_{U,k+1} := y − d_k` and
`x_{L,k+1} := y + d_k`, which exclude the integers strictly between grid points; with that
definition the second induction event of the proof of Theorem 2 can fail (`f = (9, 6, 3, 2.5,
3.2, 6, 9)`, `S = {1, 3, 5, 7}`, `d = 2`, `x = 3`, `y = 5`: then `x_U = 3` excludes the
minimizer `4`). The corrected bounds are `y`. The algorithm itself does not use `x_L`, `x_U`. -/
def typeIUpdate (st : SUSState) (j l : ℕ) : SUSState :=
  if j < l then
    { st with k := st.k + 1, M := l, xU := st.x0 + l * st.s }
  else
    { st with k := st.k + 1, x0 := st.x0 + (l + 1) * st.s, M := st.M - (l + 1),
              xL := st.x0 + l * st.s }

end LocalDOvS.SUS
