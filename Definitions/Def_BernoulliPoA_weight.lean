import Mathlib

namespace BernoulliPoA

/-- **Participation weight** `p(I) = ∏_{j ∈ I} p_j ∏_{j ∉ I} (1 - p_j)`. Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, §2.2, p.13: the probability
that the set of active players is exactly `I` when each `j` is active independently with probability `p_j`.

**Formalization Note** The product runs over all players, so `weight p I` already contains the factor `p_i` for `i ∈ I`. -/
noncomputable def weight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (I : Finset ι) : ℝ :=
  ∏ j, if j ∈ I then p j else 1 - p j

end BernoulliPoA
