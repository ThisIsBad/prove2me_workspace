import Mathlib
import Definitions.Def_CongestionPoA_AsymSum_Model
import Definitions.Def_BernoulliPoA_weight
import Definitions.Def_BernoulliPoA_restrict
open CongestionPoA.AsymSum

namespace BernoulliPoA

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-- **Expected player cost** `C_i(s)`. Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, §2.2, display (13), p.13:
`C_i(s) = ∑_{e ∈ s_i} ∑_{I ∋ i} p(I) c_e(n^I_e(s))`.

**Formalization Note** The two sums of (13) are written in the other order. An absent player has no cost: only `I ∋ i`
occur, and `weight p I` already contains the factor `p_i`. -/
noncomputable def expCost (G : CongestionGame ι E) (p : ι → ℝ) (s : ι → Finset E) (i : ι) : ℝ :=
  ∑ I ∈ Finset.univ.filter (fun I : Finset ι => i ∈ I), weight p I * cost G (restrict s I) i

end BernoulliPoA
