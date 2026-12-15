import Mathlib
import Definitions.Def_SelfAdaptingFNR_WDP

open scoped Classical

namespace SelfAdaptingFNR

variable {J K T : ℕ}

/-- A **DLP variable**: `x t s a` is the joint state–action probability `x_t(s,a)`. -/
abbrev WDP.DLPVar (M : WDP J K T) : Type :=
  (t : ℕ) → ((j : Fin J) → M.S t j) → ((j : Fin J) → M.Act t j) → ℝ

/-- Feasibility for **(DLP)**, the dual of the linear-programming formulation (PLP) of the Bellman
equations (1), Nadarajah & Cire, SSRN 4081430 (Aug. 2023), §2.1, p.7:
1. `∑_{a ∈ 𝒜₀(s⁰)} x₀(s⁰, a) = 1`;
2. `∑_{a ∈ 𝒜_t(s)} x_t(s, a) = ∑_{s′ ∈ 𝒮_{t−1}} ∑_{a′ ∈ 𝒜_{t−1}(s′)} ℙ(s|s′,a′) x_{t−1}(s′,a′)` for
   `t ∈ 𝒯 ∖ {0}` and `s ∈ 𝒮_t`;
3. `x_t(s,a) ≥ 0` for `t ∈ 𝒯`, `s ∈ 𝒮_t`, `a ∈ 𝒜_t(s)`.

**Formalization Note.** The flow constraint is written for period `t + 1` with `t + 1 < T`. The
paper prints the right-hand summation indices as `s ∈ 𝒮_{t−1}`, `a ∈ 𝒜_{t−1}(s)` while the
summand is in `s′, a′`; the summation runs over `s′, a′` (typo). `x` is a function of all triples;
values outside `t < T`, `a ∈ 𝒜_t(s)` occur in no constraint and no objective, so they are the
paper's absent variables. The normalization (1) is imposed only when `0 < T` (for `T = 0` there
are no decision periods and no variables). -/
def WDP.DLPFeasible (M : WDP J K T) (x : M.DLPVar) : Prop :=
  (0 < T → ∑ a ∈ M.actionSet 0 M.s0, x 0 M.s0 a = 1) ∧
  (∀ t, t + 1 < T → ∀ s : (j : Fin J) → M.S (t + 1) j,
    ∑ a ∈ M.actionSet (t + 1) s, x (t + 1) s a =
      ∑ s' : (j : Fin J) → M.S t j, ∑ a' ∈ M.actionSet t s', M.transProb t s' a' s * x t s' a') ∧
  (∀ t, t < T → ∀ (s : (j : Fin J) → M.S t j), ∀ a ∈ M.actionSet t s, 0 ≤ x t s a)

/-- The **DLP objective** `∑_{t ∈ 𝒯} ∑_{s ∈ 𝒮_t} ∑_{a ∈ 𝒜_t(s)} r_t(s,a) x_t(s,a)` (p.7). -/
noncomputable def WDP.DLPObjective (M : WDP J K T) (x : M.DLPVar) : ℝ :=
  ∑ t ∈ Finset.range T, ∑ s : (j : Fin J) → M.S t j, ∑ a ∈ M.actionSet t s,
    M.reward t s a * x t s a

/-- The **optimal value of DLP**, the supremum in `EReal` of the objective over the feasible set
(`⊥` if the feasible set were empty, `⊤` if the objective were unbounded). -/
noncomputable def WDP.zDLP (M : WDP J K T) : EReal :=
  sSup ((fun x => (M.DLPObjective x : EReal)) '' {x | M.DLPFeasible x})

end SelfAdaptingFNR
