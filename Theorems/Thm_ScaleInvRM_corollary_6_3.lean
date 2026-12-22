import Mathlib
import Definitions.Def_ScaleInvRM_CFR

namespace ScaleInvRM

/-- Corollary 6.3 (Zhang, Anagnostides and Sandholm, arXiv:2510.04407v3, Corollary 6.3, p. 14 (PDF 16)).
Run CFR on a two-player zero-sum extensive-form game that admits a full-reach Nash equilibrium, with
AdOGD in either the optimistic or the extra-gradient setup, or with IREG-PRM+, as the local regret
minimizers. Then we achieve constant regret, read as in Theorem 6.2 (the counterfactual regrets are
bounded by a time-independent constant `C` and the average sequence form `q̄(T)` has Nash gap at most
`C/T`), and `O_T(1/√T)` best-iterate convergence: some `t ≤ T` has Nash gap of `q(t)` at most `C'/√T`.

**Formalization Note.** The three local algorithms are `IsCFRIREGRun`, `IsCFRAdOGDExtraGradRun` and
`IsCFRAdOGDOptimisticRun` (each decision point of both players; AdOGD with hyperparameter `η_j > 0`
and the frozen start of Assumption 5.4, IREG-PRM+ with `r̃(1) = 0`; the arbitrary initial strategy is
in the relative interior of the simplex, as Assumption 5.4 requires). `O_T` constants are chosen after
the game and the run, before `T`. -/
theorem corollary_6_3 (P₁ P₂ : DilatableEntropy.SeqDecisionProblem)
    (A : Matrix (DilatableEntropy.Seq P₁) (DilatableEntropy.Seq P₂) ℝ)
    (hNE : HasFullReachNash P₁ P₂ A)
    (η₁ : P₁.J → ℝ) (η₂ : P₂.J → ℝ) (hη₁ : ∀ j, 0 < η₁ j) (hη₂ : ∀ j, 0 < η₂ j)
    (xt₁ x₁ : ℕ → Behavioral P₁) (xt₂ x₂ : ℕ → Behavioral P₂)
    (hrun : IsCFRIREGRun P₁ P₂ A xt₁ x₁ xt₂ x₂ ∨
      IsCFRAdOGDExtraGradRun P₁ P₂ A η₁ η₂ xt₁ x₁ xt₂ x₂ ∨
      IsCFRAdOGDOptimisticRun P₁ P₂ A η₁ η₂ xt₁ x₁ xt₂ x₂) :
    (∃ C : ℝ, ∀ T : ℕ, 1 ≤ T →
      (∀ j : P₁.J, cfRegret P₁ (fun t => cfUtil₁ P₁ P₂ A (x₁ t) (x₂ t)) x₁ j T ≤ C) ∧
      (∀ j : P₂.J, cfRegret P₂ (fun t => cfUtil₂ P₁ P₂ A (x₁ t) (x₂ t)) x₂ j T ≤ C) ∧
      nashGap P₁ P₂ A (avgSeqForm P₁ x₁ T) (avgSeqForm P₂ x₂ T) ≤ C / T) ∧
    (∃ C' : ℝ, ∀ T : ℕ, 1 ≤ T → ∃ t : ℕ, 1 ≤ t ∧ t ≤ T ∧
      nashGap P₁ P₂ A (seqForm P₁ (x₁ t)) (seqForm P₂ (x₂ t)) ≤ C' / Real.sqrt T) := by sorry

end ScaleInvRM

