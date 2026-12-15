import Mathlib
import Definitions.Def_StructBandit_PPrime

open scoped BigOperators

namespace StructBandit

/-- **Lemma 9 (Stability of the Optimal Arm and Continuity of the Maximal Reward)**, with part (ii)
corrected. Van Parys & Golrezaei, arXiv:2007.07302v3, Lemma 9, p.54 (proof App. F, p.70).

Let `P_u(x⋆₀)` be the set of reward distributions `P ∈ P_Ω` with the unique optimal arm `x⋆₀`. Then
(i) `P_u(x⋆₀)` is open (relative to `P_Ω`), and
(ii) for every `P ∈ int(𝒫)` **with a unique optimal arm** and every arm `x′ ∈ X`, the maximum reward
`Q ↦ Rewmax(x′,Q)` is continuous at `P` (within `P_Ω`).

**Formalization Note.** Printed (ii) asserts continuity at every `P ∈ int(𝒫)`, which fails when `P` has
two optimal arms (two Bernoulli arms with equal means `1/2`, `𝒫 = P_Ω`: `Rewmax(a,P) = 1/2`, but raising the
other arm's mean by `1/n` gives `Rewmax(a,Qₙ) = 1`). The proof treats `P ∈ P_u(x⋆₀)` (p.70), the case in
which the lemma is used (`P ∈ 𝒫′`). -/
theorem lemma_9 {X : Type*} [Fintype X] [Nonempty X] {R : Finset ℝ} {S : Set (R → X → ℝ)}
    (hS : IsStructureSet S) :
    (∀ x₀ : X, ∃ U : Set (R → X → ℝ), IsOpen U ∧
        {Q | Q ∈ POmega R X ∧ optArms Q = {x₀}} = U ∩ POmega R X) ∧
    (∀ P ∈ relInt S, ∀ x₀ : X, optArms P = {x₀} → ∀ x' : X,
        ContinuousWithinAt (fun Q => rewMax S x' Q) (POmega R X) P) := by sorry

end StructBandit

