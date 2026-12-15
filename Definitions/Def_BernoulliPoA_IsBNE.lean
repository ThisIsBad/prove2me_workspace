import Mathlib
import Definitions.Def_CongestionPoA_AsymSum_Model
import Definitions.Def_BernoulliPoA_expCost
open CongestionPoA.AsymSum

namespace BernoulliPoA

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-- **Bayes-Nash equilibrium.** Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, Definition 1, p.13: a strategy profile `ŝ` such that
`C_i(ŝ) ≤ C_i(s_i, ŝ_{-i})` for each player `i` and all `s_i ∈ S_i`. `NE(Γ^p)` is the set of these profiles.

**Formalization Note** A Lean map `ι → Finset E` is not automatically a profile, so `IsProfile G s` is part of the definition. -/
def IsBNE (G : CongestionGame ι E) (p : ι → ℝ) (s : ι → Finset E) : Prop :=
  IsProfile G s ∧ ∀ i, ∀ S ∈ G.strategies i, expCost G p s i ≤ expCost G p (Function.update s i S) i

end BernoulliPoA
