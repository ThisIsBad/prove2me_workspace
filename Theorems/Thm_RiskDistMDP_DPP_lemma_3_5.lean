import Mathlib
import Definitions.Def_RiskDistMDP_DPP_RiskMDP
import Definitions.Def_RiskDistMDP_DPP_Assumption213
import Definitions.Def_RiskDistMDP_DPP_G
import Definitions.Def_RiskDistMDP_DPP_H0
import Definitions.Def_RiskDistMDP_DPP_IsLinf

set_option autoImplicit false

open MeasureTheory Filter Set Topology

namespace RiskDistMDP.DPP

/-- **Lemma 3.5** (arXiv:2203.09612v4, p.17). Under Assumption 2.13 (iv), for every `t ∈ ℕ`, `λ ∈ Λ` and
`v₁, v₂ ∈ ℓ^∞(𝕏, ℬ(𝕏))`, `‖G^λ_t v₁ − G^λ_t v₂‖_∞ ≤ γ‖v₁ − v₂‖_∞` and
`|H₀ v₁ − H₀ v₂| ≤ γ‖v₁ − v₂‖_∞`.

**Formalization Note** `‖v₁ − v₂‖_∞` enters through any `c` with `|v₁ − v₂| ≤ c`. Both bounds are
written as two one-sided inequalities in `EReal`. For `G` (finite-valued, Lemma 3.1) this is the
absolute-value bound. For `H₀`, which may be `+∞` (`σ₀` is not covered by Assumption 2.6), the
one-sided form is the meaningful one and equals the printed bound whenever `H₀` is finite. -/
theorem lemma_3_5 {𝕏 𝔸 : Type*} [TopologicalSpace 𝕏] [PolishSpace 𝕏] [MeasurableSpace 𝕏] [BorelSpace 𝕏]
    [TopologicalSpace 𝔸] [PolishSpace 𝔸] [MeasurableSpace 𝔸] [BorelSpace 𝔸]
    (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (b : ℕ → ℝ) (hiv : A213iv R.toBorelMDP b)
    (t : ℕ) (ht : 1 ≤ t) (l : ProbabilityMeasure 𝔸) (v₁ v₂ : 𝕏 → ℝ) (hv₁ : IsLinf v₁)
    (hv₂ : IsLinf v₂) (c : ℝ) (hc : ∀ y, |v₁ y - v₂ y| ≤ c) :
    (∀ x, G R t l v₁ x ≤ G R t l v₂ x + ((R.γ * c : ℝ) : EReal) ∧
      G R t l v₂ x ≤ G R t l v₁ x + ((R.γ * c : ℝ) : EReal)) ∧
    (H0 R v₁ ≤ H0 R v₂ + ((R.γ * c : ℝ) : EReal) ∧
      H0 R v₂ ≤ H0 R v₁ + ((R.γ * c : ℝ) : EReal)) := by sorry

end RiskDistMDP.DPP

