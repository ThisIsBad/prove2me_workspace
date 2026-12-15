import Mathlib

namespace BernoulliPoA

/-- **The profile of the active players.** Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, §2.2, display (12), p.13: the strategies of the players outside
`I` are discarded, so that the realized load `n^I_e(s) = ∑_{j ∈ I} 1_{e ∈ s_j}` of (12) is `load (restrict s I) e`.

**Formalization Note** `restrict s I` is in general not a strategy profile of the game (an absent player "uses" `∅`); it
is only an argument of `load`, `cost` and `sumCost`. -/
def restrict {ι E : Type*} [DecidableEq ι] (s : ι → Finset E) (I : Finset ι) : ι → Finset E :=
  fun i => if i ∈ I then s i else ∅

end BernoulliPoA
