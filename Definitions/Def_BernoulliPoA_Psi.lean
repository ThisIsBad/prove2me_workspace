import Mathlib
import Definitions.Def_BernoulliPoA_triples
import Definitions.Def_BernoulliPoA_beta
open scoped ENNReal

namespace BernoulliPoA

/-- **The convex function** `Ψ`. Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, Lemma EC.1, p.ec1: `Ψ(ω) = sup_{(c,k,m) ∈ T} β_{c,k,m}(ω)`.

**Formalization Note** The supremum lies in `ℝ≥0∞`, so an unbounded family gives `⊤` (Lean's real `⨆` would give `0`). For `ω ≥ 1`
and `T ≠ ∅` it dominates `β_{c,1,0}(ω) = ω > 0`, so `ENNReal.ofReal` loses nothing there; for `T = ∅` it is `0`. -/
noncomputable def Psi (C : Set (ℕ → ℝ)) (q ω : ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ triples C, ENNReal.ofReal (beta q t ω)

end BernoulliPoA
