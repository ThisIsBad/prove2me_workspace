import Mathlib
import Definitions.Def_LocalDOvS_SUS_SUSState

namespace LocalDOvS.SUS

/-- The active set `S_k = {x0 + j · s : j < M}` of a state of the shrinking uniform sampling
algorithm (Zhang–Zheng–Lavaei, arXiv:2012.02427v2, Algorithm 2, p.15). -/
def actSet (st : SUSState) : Finset ℕ :=
  (Finset.range st.M).image (fun j => st.x0 + j * st.s)

end LocalDOvS.SUS
