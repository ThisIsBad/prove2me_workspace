import Mathlib
import Definitions.Def_ScaleInvRM_RegretMatching
import Definitions.Def_ScaleInvRM_AdOGD
import Definitions.Def_ScaleInvRM_EFG

namespace ScaleInvRM

/-!
# CFR runs with IREG-PRM+ and with AdOGD (optimistic and extra-gradient setups)

Zhang, Anagnostides and Sandholm, arXiv:2510.04407v3: CFR (p. 14, PDF 16), IREG-PRM+ (p. 11,
PDF 13), AdOGD (p. 21, PDF 23), the learning setups of Algorithm 5 (p. 26, PDF 28) and the frozen
start of Assumption 5.4 (pp. 11–12, PDF 13–14), as used in Corollary 6.3.

**Formalization Note.**
* In CFR every decision point `j` of either player runs its own regret minimizer on `Δ(A_j)`; the
  joint behavioral iterate is `(x₁(t), x₂(t))` and the utility observed at `j` is the counterfactual
  utility `u_j(t) = F_j(x(t))` (`cfUtil₁`/`cfUtil₂` at the iterate).
* **IREG-PRM+** (`IsCFRIREGRun`): at each `j`, IR-PRM+ (`IsIRPRMRun true`) with `r̃_j(1) = 0` in the
  extra-gradient setup of Algorithm 5: the pre-iterate is `x̃_j(t) = NextStrategy(0)`, which for
  IR-PRM+ is the state `x̃_j(t)` of Algorithm 2 (with `r̃ ≥ 0`, line 8 gives `γ = 0`); the prediction is
  `m_j(t) = F_j(x̃(t))`, the counterfactual utility at the joint pre-iterate; the iterate is
  `x_j(t) = NextStrategy(m_j(t))`. The internal vectors `r̃_j, m̂_j, r_j` are existentially quantified.
  The arbitrary initial strategy `x̃_j(1)` (line 3, `r̃(1) = 0`) is taken in the relative interior of
  `Δ(A_j)`, as Assumption 5.4 requires of the initial point.
* **AdOGD with the frozen start of Assumption 5.4** (`IsFrozenAdOGD η₀ m u xt x`) at one decision
  point: `x̃(1) ∈ Δ(A_j)` has all entries positive; while every past utility is a constant vector, nothing
  moves (`x̃(t) = x(t) = x̃(1)`); from the first round `s` whose utility is not constant on, the shifted
  sequences `t ↦ (·)(t + s − 1)` form an AdOGD run on `Δ(A_j)` with the adaptive schedule of
  Theorem A.1 (hyperparameter `η₀`), i.e. Theorem A.1's `η(1) = η(2)` convention is applied at round
  `s` (p. 12, PDF 14: "β may not be able to be set to a positive number until the first iteration on
  which the regret minimizer's prediction is incorrect").
* The predictions of the two AdOGD setups: `m_j(t) = 0` while frozen (Assumption 5.4); afterwards
  `m_j(t) = F_j(x̃(t))` (extra-gradient, `IsCFRAdOGDExtraGradRun`, with `x̃(t)` the AdOGD state, which
  is `NextStrategy(0)`) or `m_j(t) = u_j(t−1)` (optimistic, `IsCFRAdOGDOptimisticRun`; Algorithm 5's
  simultaneous setup `NextStrategy(u(t−1))`). Each decision point may have its own `η₀_j > 0`.
-/

open Finset DilatableEntropy

/-- Every utility before round `t` is a constant vector. -/
def FrozenBefore {α : Type} (u : ℕ → α → ℝ) (t : ℕ) : Prop :=
  ∀ τ : ℕ, 1 ≤ τ → τ < t → IsConstVec (u τ)

/-- The sequence shifted to start at round `s`: `t ↦ f(t + s − 1)` (so round `1` is round `s`). -/
def shiftFrom {β : Type} (f : ℕ → β) (s : ℕ) : ℕ → β := fun t => f (t + s - 1)

/-- AdOGD on `Δ(α)` with the frozen start of Assumption 5.4 and the adaptive schedule of
Theorem A.1 (hyperparameter `η₀`) started at the first round with a non-constant utility. -/
def IsFrozenAdOGD {α : Type} [Fintype α] (η₀ : ℝ) (m u xt x : ℕ → α → ℝ) : Prop :=
  xt 1 ∈ stdSimplex ℝ α ∧ (∀ a, 0 < xt 1 a) ∧
  (∀ t : ℕ, 1 ≤ t → FrozenBefore u t → xt t = xt 1 ∧ x t = xt 1) ∧
  ∀ s : ℕ, 1 ≤ s → ¬ IsConstVec (u s) → FrozenBefore u s →
    ∃ η : ℕ → ℝ, IsAdaptiveRate η₀ (shiftFrom m s) (shiftFrom u s) η ∧
      IsAdOGDRun (stdSimplex ℝ α) η (shiftFrom m s) (shiftFrom u s) (shiftFrom xt s) (shiftFrom x s)

open Classical in
/-- The prediction of Assumption 5.4: `0` while frozen, `f t` afterwards. -/
noncomputable def frozenPrediction {α : Type} (u f : ℕ → α → ℝ) (t : ℕ) : α → ℝ :=
  if FrozenBefore u t then 0 else f t

/-- **CFR with IREG-PRM+** at every decision point of both players (Corollary 6.3). -/
def IsCFRIREGRun (P₁ P₂ : SeqDecisionProblem) (A : Matrix (Seq P₁) (Seq P₂) ℝ)
    (xt₁ x₁ : ℕ → Behavioral P₁) (xt₂ x₂ : ℕ → Behavioral P₂) : Prop :=
  (∀ j : P₁.J, ∃ rt mm r : ℕ → P₁.A j → ℝ,
    IsIRPRMRun true (fun t => cfUtil₁ P₁ P₂ A (xt₁ t) (xt₂ t) j)
      (fun t => cfUtil₁ P₁ P₂ A (x₁ t) (x₂ t) j) rt (fun t => xt₁ t j) mm r (fun t => x₁ t j) ∧
    rt 1 = 0 ∧ ∀ a, 0 < xt₁ 1 j a) ∧
  (∀ j : P₂.J, ∃ rt mm r : ℕ → P₂.A j → ℝ,
    IsIRPRMRun true (fun t => cfUtil₂ P₁ P₂ A (xt₁ t) (xt₂ t) j)
      (fun t => cfUtil₂ P₁ P₂ A (x₁ t) (x₂ t) j) rt (fun t => xt₂ t j) mm r (fun t => x₂ t j) ∧
    rt 1 = 0 ∧ ∀ a, 0 < xt₂ 1 j a)

/-- **CFR with AdOGD in the extra-gradient setup** at every decision point (Corollary 6.3):
prediction `F_j(x̃(t))` after the frozen phase, `x̃` the AdOGD states. -/
def IsCFRAdOGDExtraGradRun (P₁ P₂ : SeqDecisionProblem) (A : Matrix (Seq P₁) (Seq P₂) ℝ)
    (η₁ : P₁.J → ℝ) (η₂ : P₂.J → ℝ)
    (xt₁ x₁ : ℕ → Behavioral P₁) (xt₂ x₂ : ℕ → Behavioral P₂) : Prop :=
  (∀ j : P₁.J, IsFrozenAdOGD (η₁ j)
    (frozenPrediction (fun t => cfUtil₁ P₁ P₂ A (x₁ t) (x₂ t) j)
      (fun t => cfUtil₁ P₁ P₂ A (xt₁ t) (xt₂ t) j))
    (fun t => cfUtil₁ P₁ P₂ A (x₁ t) (x₂ t) j) (fun t => xt₁ t j) (fun t => x₁ t j)) ∧
  (∀ j : P₂.J, IsFrozenAdOGD (η₂ j)
    (frozenPrediction (fun t => cfUtil₂ P₁ P₂ A (x₁ t) (x₂ t) j)
      (fun t => cfUtil₂ P₁ P₂ A (xt₁ t) (xt₂ t) j))
    (fun t => cfUtil₂ P₁ P₂ A (x₁ t) (x₂ t) j) (fun t => xt₂ t j) (fun t => x₂ t j))

/-- **CFR with AdOGD in the optimistic setup** at every decision point (Corollary 6.3): prediction
`u_j(t−1)` after the frozen phase; `x̃` are the AdOGD states. -/
def IsCFRAdOGDOptimisticRun (P₁ P₂ : SeqDecisionProblem) (A : Matrix (Seq P₁) (Seq P₂) ℝ)
    (η₁ : P₁.J → ℝ) (η₂ : P₂.J → ℝ)
    (xt₁ x₁ : ℕ → Behavioral P₁) (xt₂ x₂ : ℕ → Behavioral P₂) : Prop :=
  (∀ j : P₁.J, IsFrozenAdOGD (η₁ j)
    (frozenPrediction (fun t => cfUtil₁ P₁ P₂ A (x₁ t) (x₂ t) j)
      (fun t => cfUtil₁ P₁ P₂ A (x₁ (t - 1)) (x₂ (t - 1)) j))
    (fun t => cfUtil₁ P₁ P₂ A (x₁ t) (x₂ t) j) (fun t => xt₁ t j) (fun t => x₁ t j)) ∧
  (∀ j : P₂.J, IsFrozenAdOGD (η₂ j)
    (frozenPrediction (fun t => cfUtil₂ P₁ P₂ A (x₁ t) (x₂ t) j)
      (fun t => cfUtil₂ P₁ P₂ A (x₁ (t - 1)) (x₂ (t - 1)) j))
    (fun t => cfUtil₂ P₁ P₂ A (x₁ t) (x₂ t) j) (fun t => xt₂ t j) (fun t => x₂ t j))

end ScaleInvRM
