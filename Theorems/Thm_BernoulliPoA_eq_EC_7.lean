import Mathlib
import Definitions.Def_BernoulliPoA_IsCostClass
import Definitions.Def_BernoulliPoA_gammaPr
import Definitions.Def_BernoulliPoA_triples
import Definitions.Def_BernoulliPoA_PsiF
open scoped ENNReal
open scoped NNReal

namespace BernoulliPoA

/-- **Proof of Theorem 3, Case 2: reduction to a finite family, (EC.7).** Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, proof of Theorem 3, Case 2, (EC.7), pp.ec3–ec4: if `c(k) > 0` for all `c ∈ C \ {c₀}` and `k ≥ 1`, then for each
`M < γ_pr(C, q)` there is a finite `F ⊂ T` containing a triple `(c, 1, 0)` such that `Ψ_F(ω) > M` for all `ω ≥ 0` and `Ψ_F` attains its minimum over `ω ≥ 0` at some `ω̄ ≥ 0`.

**Formalization Note** `M` is taken in `ℝ≥0`. A negative `M` is covered by `M = 0` unless `γ_pr = 0`, in which case `T = ∅` and the paper's Case 2 does not arise. The minimum
`γ_pr(F)` of the paper is `PsiF q F hF ω̄`, strictly larger than `M` by the third clause. -/
theorem eq_EC_7 {C : Set (ℕ → ℝ)} (hC : IsCostClass C) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hpos : ∀ c ∈ C, (∃ j, 1 ≤ j ∧ c j ≠ 0) → ∀ k, 1 ≤ k → 0 < c k)
    (M : ℝ≥0) (hM : (M : ℝ≥0∞) < gammaPr C q) :
    ∃ (F : Finset ((ℕ → ℝ) × ℕ × ℕ)) (hF : F.Nonempty),
      (↑F ⊆ triples C) ∧ (∃ c, (c, 1, 0) ∈ F) ∧
      (∀ ω : ℝ, 0 ≤ ω → (M : ℝ) < PsiF q F hF ω) ∧
      ∃ ωbar : ℝ, 0 ≤ ωbar ∧ ∀ ω : ℝ, 0 ≤ ω → PsiF q F hF ωbar ≤ PsiF q F hF ω := by sorry

end BernoulliPoA

