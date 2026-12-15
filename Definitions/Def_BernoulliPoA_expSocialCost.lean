import Mathlib
import Definitions.Def_CongestionPoA_AsymSum_Model
import Definitions.Def_BernoulliPoA_weight
import Definitions.Def_BernoulliPoA_restrict
open CongestionPoA.AsymSum

namespace BernoulliPoA

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-- **Expected social cost** `C(s)`. Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, §2.2, display (14), p.13, and §3, display (21), p.15:
`C(s) = E[∑_e n^I_e(s) c_e(n^I_e(s))]`, the expectation being the finite sum over the realized set `I` with weights `p(I)`.

**Formalization Note** `sumCost G (restrict s I)` is `∑_i ∑_{e ∈ s_i, i ∈ I} c_e(n^I_e(s)) = ∑_e n^I_e(s) c_e(n^I_e(s))`.
The equality `C(s) = ∑_i C_i(s)` of (21) is checked in `Solutions/verification/BernoulliPoA_sanity.lean`. -/
noncomputable def expSocialCost (G : CongestionGame ι E) (p : ι → ℝ) (s : ι → Finset E) : ℝ :=
  ∑ I : Finset ι, weight p I * sumCost G (restrict s I)

end BernoulliPoA
