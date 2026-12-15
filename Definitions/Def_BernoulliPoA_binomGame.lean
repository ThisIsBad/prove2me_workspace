import Mathlib
import Definitions.Def_CongestionPoA_AsymSum_Model
import Definitions.Def_BernoulliPoA_binomExp
open CongestionPoA.AsymSum

namespace BernoulliPoA

/-- **The game `Γ_q` with costs `c^q_e`.** Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, Corollary 1, p.15: same players, resources and strategies as `G`,
with each cost `c_e` replaced by its binomial expectation `c^q_e`. -/
noncomputable def binomGame {ι E : Type*} (G : CongestionGame ι E) (q : ℝ) : CongestionGame ι E where
  strategies := G.strategies
  latency := fun e => binomExp (G.latency e) q

end BernoulliPoA
