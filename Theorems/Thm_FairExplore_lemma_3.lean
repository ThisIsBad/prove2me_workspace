import Mathlib
import Definitions.Def_FairExplore_KArmed

open MeasureTheory

namespace FairExplore

/-- Lemma 3: for any group `g`, arm `a ∈ A^g` and `L < θ(a) < U`,
`∑_{t=1}^T Pr(Pull_t(a), θ̂_t(a) ∉ [L, U]) = O(1)`, the constant depending on the instance and
`L, U`. Baek & Farias, *Fair Exploration via Axiomatic Bargaining*, arXiv:2106.02553v2, Lemma 3, pp.32–33.

**Formalization Note** Step `s` is paper time `s + 1`; `θ̂_t(a)` is the empirical mean before the
pull. `O(1)` is `∃ C T₀, ∀ T ≥ T₀, … ≤ C`. Any admissible measurable policy. -/
theorem lemma_3 {γ α : Type*} [Fintype γ] [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [DecidableEq γ]
    [Fintype α] [DecidableEq α]
    (S : GroupedStructure γ α) (θ : α → ℝ) (hθ : InKClass θ)
    (π : Policy γ α) (hπA : IsAdmissible S.A π) (hπM : IsMeasurablePolicy π)
    (g : γ) (a : α) (ha : a ∈ S.A g) (L U : ℝ) (hL : L < θ a) (hU : θ a < U) :
    ∃ C T₀ : ℝ, ∀ T : ℕ, T₀ ≤ T →
      ∑ s ∈ Finset.range T,
          (law S (gaussLaw θ) {ω | arm π ω s = a ∧ (hist π ω s).mean a ∉ Set.Icc L U}).toReal ≤ C := by sorry

end FairExplore

