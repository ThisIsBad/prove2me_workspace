import Mathlib
import Definitions.Def_BernoulliPoA_IsCostClass
import Definitions.Def_BernoulliPoA_prophetSmoothParams
import Definitions.Def_BernoulliPoA_gammaPr
import Definitions.Def_BernoulliPoA_Psi
open scoped ENNReal

namespace BernoulliPoA

/-- **Lemma EC.1.** Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, Lemma EC.1 and its proof, p.ec1: `γ_pr(C, q) = inf_{ω ≥ 1} Ψ(ω)`.

**Formalization Note** The two clauses are the two cases of the paper's proof. (a) If `c(k) = 0` for some `c ∈ C \ {c₀}` and `k ≥ 1`, no pair satisfies (28) and `γ_pr = ∞`; in this case
the paper's `Ψ` is `∞` by the division by `c(k) = 0` of (EC.3), which a real quotient cannot express. (b) Otherwise every quotient in `β` is meaningful and (EC.2) holds in `ℝ≥0∞`.
Together the clauses cover every family `C`. -/
theorem lemma_EC_1 {C : Set (ℕ → ℝ)} (hC : IsCostClass C) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ((∃ c ∈ C, (∃ j, 1 ≤ j ∧ c j ≠ 0) ∧ ∃ k, 1 ≤ k ∧ c k = 0) →
      prophetSmoothParams C q = ∅ ∧ gammaPr C q = ⊤) ∧
    ((∀ c ∈ C, (∃ j, 1 ≤ j ∧ c j ≠ 0) → ∀ k, 1 ≤ k → 0 < c k) →
      gammaPr C q = ⨅ ω ∈ Set.Ici (1 : ℝ), Psi C q ω) := by sorry

end BernoulliPoA

