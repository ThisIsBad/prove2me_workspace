import Mathlib
import Definitions.Def_BernoulliPoA_prophetSmoothParams
open scoped ENNReal

namespace BernoulliPoA

/-- **The prophet smoothness bound** `γ_pr(C, q)`. Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, §3.2, display (29), p.19:
`γ_pr(C, q) = inf {λ / (1 - μ) : (λ, μ) satisfies (28)}`.

**Formalization Note** The value lies in `ℝ≥0∞`, with `inf ∅ = ⊤`, which is the value `γ_pr(C, q) = ∞` of the proof of Lemma EC.1
(p.ec1). -/
noncomputable def gammaPr (C : Set (ℕ → ℝ)) (q : ℝ) : ℝ≥0∞ :=
  ⨅ x ∈ prophetSmoothParams C q, ENNReal.ofReal (x.1 / (1 - x.2))

end BernoulliPoA
