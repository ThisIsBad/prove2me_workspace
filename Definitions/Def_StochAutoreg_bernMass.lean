import Mathlib

namespace StochAutoreg

/-- The mass of a Bernoulli law of mean `p` at a token: `p` at `1` (`true`), `1 - p` at `0` (`false`).
Doron-Arad–Mehalel–Mossel, *Stochastic Autoregressive Learning*, arXiv:2608.07224, §1.1, p.2. -/
noncomputable def bernMass (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

end StochAutoreg
