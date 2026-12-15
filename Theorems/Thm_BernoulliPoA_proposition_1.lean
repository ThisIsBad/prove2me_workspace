import Mathlib
import Definitions.Def_CongestionPoA_AsymSum_Model
import Definitions.Def_BernoulliPoA_expCost
import Definitions.Def_BernoulliPoA_expPotential
import Definitions.Def_BernoulliPoA_IsBNE
open CongestionPoA.AsymSum

namespace BernoulliPoA

/-- **Proposition 1.** Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, Proposition 1, p.13, with (15), p.13, and (16), p.14: every Bernoulli congestion game is an exact potential game,
with the expected Rosenthal potential `Φ` of (16), and `NE(Γ^p)` is nonempty.

**Formalization Note** The first clause is (15) for each profile `s` and each unilateral deviation. Costs are arbitrary reals, since
the identity uses neither their sign nor their monotonicity, and `p_i ∈ [0,1]` covers the paper's `p_i ∈ (0,1]`. -/
theorem proposition_1 {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
    (G : CongestionGame ι E) (p : ι → ℝ) (hne : ∀ i, (G.strategies i).Nonempty)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    (∀ s, IsProfile G s → ∀ i, ∀ S ∈ G.strategies i,
      expCost G p (Function.update s i S) i - expCost G p s i =
        expPotential G p (Function.update s i S) - expPotential G p s) ∧
    ∃ s, IsBNE G p s := by sorry

end BernoulliPoA

