import Mathlib
import Definitions.Def_CongestionPoA_AsymSum_Model
import Definitions.Def_BernoulliPoA_IsCostClass
import Definitions.Def_BernoulliPoA_PPoA
import Definitions.Def_BernoulliPoA_InClassQ
open CongestionPoA.AsymSum

namespace BernoulliPoA

/-- **Proof of Theorem 3, Case 1.** Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, proof of Theorem 3, Case 1, pp.ec2–ec3: if `c(k) = 0` for some `c ∈ C \ {c₀}` and `k ≥ 1`, there is a Bernoulli congestion game
with costs in `C` and homogeneous probabilities `p_i ≡ q` such that `PPoA(Γ^p) = ∞`. -/
theorem case_1 {C : Set (ℕ → ℝ)} (hC : IsCostClass C) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {c : ℕ → ℝ} (hc : c ∈ C) (hc0 : ∃ j, 1 ≤ j ∧ c j ≠ 0) {k : ℕ} (hk : 1 ≤ k) (hck : c k = 0) :
    ∃ (n r : ℕ) (G : CongestionGame (Fin n) (Fin r)) (p : Fin n → ℝ),
      InClassQ C q G p ∧ (∀ i, p i = q) ∧ PPoA G p = ⊤ := by sorry

end BernoulliPoA

