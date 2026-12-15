import Mathlib
import Definitions.Def_CongestionPoA_AsymSum_Model
import Definitions.Def_BernoulliPoA_IsCostClass
import Definitions.Def_BernoulliPoA_weight
import Definitions.Def_BernoulliPoA_restrict
import Definitions.Def_BernoulliPoA_expCost
import Definitions.Def_BernoulliPoA_expSocialCost
import Definitions.Def_BernoulliPoA_InClassQ
import Definitions.Def_BernoulliPoA_prophetSmoothParams
open CongestionPoA.AsymSum

namespace BernoulliPoA

/-- **The prophet-like deviation bound (EC.4), in the form (EC.5).** Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, proof of Proposition 2, displays (EC.4) and (EC.5), pp.ec1–ec2: for `(λ, μ)` satisfying (28),
any strategy profile `s` and the prophet's profiles `(s^I)_I`,
`∑_i ∑_{I ∋ i} (p(I) / p_i) C_i(s^I_i, s_{-i}) ≤ λ C_pr + μ C(s)`.

**Formalization Note** The left side is `R` of (EC.5), i.e. the expected deviation cost of the prophet-like strategies with the mixed strategies written out, and
`∑_I p(I) ∑_e n^I_e(s^I) c_e(n^I_e(s^I))` is `C_pr` of (25) when `s^I` solves (24). The statement holds for every family `(s^I)_I` of profiles, optimal or not, as (28)
is applied at `k = n^I_e(s^I)` whatever `s^I` is; the paper's case is the family of minimizers. -/
theorem eq_EC_4 {n r : ℕ} {C : Set (ℕ → ℝ)} (hC : IsCostClass C) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (G : CongestionGame (Fin n) (Fin r)) (p : Fin n → ℝ) (hG : InClassQ C q G p)
    {lam mu : ℝ} (hx : (lam, mu) ∈ prophetSmoothParams C q)
    (s : Fin n → Finset (Fin r)) (hs : IsProfile G s)
    (sI : Finset (Fin n) → Fin n → Finset (Fin r)) (hsI : ∀ I, IsProfile G (sI I)) :
    ∑ i, ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => i ∈ I),
        (weight p I / p i) * expCost G p (Function.update s i (sI I i)) i ≤
      lam * ∑ I : Finset (Fin n), weight p I * sumCost G (restrict (sI I) I) +
        mu * expSocialCost G p s := by sorry

end BernoulliPoA

