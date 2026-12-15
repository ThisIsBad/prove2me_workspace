import Mathlib
import Definitions.Def_CongestionPoA_AsymSum_Model
import Definitions.Def_BernoulliPoA_expSocialCost
import Definitions.Def_BernoulliPoA_IsBNE
import Definitions.Def_BernoulliPoA_prophetCost
open CongestionPoA.AsymSum
open scoped ENNReal

namespace BernoulliPoA

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-- **Prophet price of anarchy** `PPoA(Γ^p)`. Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, §3, display (26), p.16: `PPoA(Γ^p) = max_{s ∈ NE(Γ^p)} C(s) / C_pr`.

**Formalization Note** The ratio is taken in `ℝ≥0∞`: `x / 0 = ⊤` for `x > 0`, which is the value `PPoA(Γ^p) = ∞` of Case 1 of
the proof of Theorem 3 (p.ec3), and `0 / 0 = 0`. The paper fixes no value of `0 / 0` in (26); see the goal `theorem_3` for this
reading. `NE(Γ^p)` is nonempty by Proposition 1, so the supremum is not over the empty set, and it is a maximum because
there are finitely many profiles. -/
noncomputable def PPoA (G : CongestionGame ι E) (p : ι → ℝ) : ℝ≥0∞ :=
  ⨆ s : ι → Finset E, ⨆ _ : IsBNE G p s, ENNReal.ofReal (expSocialCost G p s) / prophetCost G p

end BernoulliPoA
