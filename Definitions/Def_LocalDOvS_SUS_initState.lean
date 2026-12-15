import Mathlib
import Definitions.Def_LocalDOvS_SUS_SUSState

namespace LocalDOvS.SUS

/-- The initial state of the shrinking uniform sampling algorithm (Zhang–Zheng–Lavaei,
arXiv:2012.02427v2, Algorithm 2, lines 1–2, p.15, and p.ec14): `k = 1`, `S_1 = X = [N]`, step
size `s = 1`, `x_{L,1} = 1`, `x_{U,1} = N`, and no simulation made. -/
def initState (N : ℕ) : SUSState where
  k := 1
  x0 := 1
  s := 1
  M := N
  xL := 1
  xU := N
  cnt := fun _ => 0

end LocalDOvS.SUS
