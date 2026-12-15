import Mathlib

namespace LocalDOvS.SUS

/-- One decision of a sequential simulation-optimization algorithm (Zhang–Zheng–Lavaei,
arXiv:2012.02427v2, §2.1–2.2, pp.9–10): either simulate decision `x` once more, or stop and
return decision `x` as the solution. -/
inductive Step where
  /-- Simulate one more independent copy of `F(x, ξ_x)`. -/
  | sample (x : ℕ)
  /-- Stop and return `x`. -/
  | stop (x : ℕ)

end LocalDOvS.SUS
