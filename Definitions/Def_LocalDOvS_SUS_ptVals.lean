import Mathlib

namespace LocalDOvS.SUS

/-- The outputs observed at decision `x` in a history `h`, in the order they were observed
(Zhang–Zheng–Lavaei, arXiv:2012.02427v2, §1.2, p.7: the evaluations `F(x, ξ_{x,j})`). Its length
is the number of simulations of `x` made so far. -/
def ptVals (h : List (ℕ × ℝ)) (x : ℕ) : List ℝ :=
  (h.filter (fun p => p.1 == x)).map Prod.snd

end LocalDOvS.SUS
