import Mathlib
import Definitions.Def_StochAutoreg_trajMass
import Definitions.Def_StochAutoreg_lastToken

namespace StochAutoreg

/-- The **`M`-step end-to-end output probability** `q_g^{e2e-M}(x) = Pr_g(Z_M = 1 | X = x)`: the total
mass of the trajectories from `x` whose last token is `1`.
Doron-Arad–Mehalel–Mossel, *Stochastic Autoregressive Learning*, arXiv:2608.07224, §1.1, p.2.

**Formalization Note.** The paper has `M ≥ 1`; at `M = 0` the value is `0` and every statement assumes
`1 ≤ M`. The trajectory sum is the primary definition; the backward recursion and the display
`q^{e2e-2}(x) = p(x)p(x1) + (1-p(x))p(x0)` of p.2 are proved in the verification file. -/
noncomputable def qE2E (g : Generator) (M : ℕ) (x : List Bool) : ℝ :=
  ∑ z : Fin M → Bool, if lastToken z = true then trajMass g M x z else 0

end StochAutoreg
