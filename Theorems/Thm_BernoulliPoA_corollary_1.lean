import Mathlib
import Definitions.Def_CongestionPoA_AsymSum_Model
import Definitions.Def_BernoulliPoA_expCost
import Definitions.Def_BernoulliPoA_expSocialCost
import Definitions.Def_BernoulliPoA_binomGame
open CongestionPoA.AsymSum

namespace BernoulliPoA

/-- **Corollary 1 (corrected (19)).** Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, Corollary 1, p.15: if `p_i ≤ q` and `r_i = p_i / q`, then `Γ^p` is equivalent, in player costs and social cost,
to the Bernoulli congestion game `Γ^r_q` with costs `c^q_e` and probabilities `r_i`. If `p_i ≡ q`, it is equivalent to the deterministic atomic congestion
game `Γ_q` with costs `c^q_e`.

**Formalization Note** The first clause is (19) with the factor `Y_i` that the printed display omits: `C_i(s) = E[Y_i ∑_{e ∈ s_i} c^q_e(N^Y_e(s))]`. This is the
cost `C_i` in `Γ^r_q`, as the corollary's sentence says and (EC.6b) uses. The printed (19) fails on two players sharing one resource with `c ≡ 1`, `q = 0.6`,
`p_i = 0.3`: `C_1 = 0.3`, while the printed right side is `0.45`. The second clause is (20). Costs need no sign condition, Lemma 1 being linear. -/
theorem corollary_1 {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
    (G : CongestionGame ι E) (p : ι → ℝ) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ q) (s : ι → Finset E) :
    (∀ i, expCost G p s i = expCost (binomGame G q) (fun j => p j / q) s i) ∧
    expSocialCost G p s = expSocialCost (binomGame G q) (fun j => p j / q) s ∧
    ((∀ i, p i = q) →
      (∀ i, expCost G p s i = cost (binomGame G q) s i) ∧
      expSocialCost G p s = sumCost (binomGame G q) s) := by sorry

end BernoulliPoA

