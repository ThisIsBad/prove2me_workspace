import Mathlib
import Definitions.Def_CongestionPoA_AsymSum_Model
import Definitions.Def_BernoulliPoA_weight
import Definitions.Def_BernoulliPoA_restrict
open CongestionPoA.AsymSum
open scoped ENNReal

namespace BernoulliPoA

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-- **Expected prophet optimal cost** `C_pr`. Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, §3, displays (24)–(25), p.16: for each realized set `I` the planner
minimizes `∑_e n^I_e(s) c_e(n^I_e(s))` over the strategy profiles `s ∈ S`, and `C_pr = ∑_I p(I) C_pr(I)`.

**Formalization Note** The value lies in `ℝ≥0∞`, because `PPoA` divides by it. For a game whose costs are nonnegative at loads
`≥ 1` and with `0 ≤ p_j ≤ 1`, `ENNReal.ofReal` loses nothing. Every strategy set being nonempty, the infimum runs over a
finite nonempty set of profiles and is the minimum of (24). -/
noncomputable def prophetCost (G : CongestionGame ι E) (p : ι → ℝ) : ℝ≥0∞ :=
  ∑ I : Finset ι, ENNReal.ofReal (weight p I) *
    ⨅ s : ι → Finset E, ⨅ _ : IsProfile G s, ENNReal.ofReal (sumCost G (restrict s I))

end BernoulliPoA
