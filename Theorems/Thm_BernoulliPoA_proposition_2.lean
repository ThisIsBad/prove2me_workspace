import Mathlib
import Definitions.Def_CongestionPoA_AsymSum_Model
import Definitions.Def_BernoulliPoA_IsCostClass
import Definitions.Def_BernoulliPoA_PPoA
import Definitions.Def_BernoulliPoA_InClassQ
import Definitions.Def_BernoulliPoA_gammaPr
open CongestionPoA.AsymSum

namespace BernoulliPoA

/-- **Proposition 2.** Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, Proposition 2, p.20: for each Bernoulli congestion game `Γ^p ∈ G(C, q)`, `PPoA(Γ^p) ≤ γ_pr(C, q)`. -/
theorem proposition_2 {n r : ℕ} {C : Set (ℕ → ℝ)} (hC : IsCostClass C) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (G : CongestionGame (Fin n) (Fin r)) (p : Fin n → ℝ) (hG : InClassQ C q G p) :
    PPoA G p ≤ gammaPr C q := by sorry

end BernoulliPoA

