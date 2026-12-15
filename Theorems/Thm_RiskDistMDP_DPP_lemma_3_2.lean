import Mathlib
import Definitions.Def_RiskDistMDP_DPP_RiskMDP
import Definitions.Def_RiskDistMDP_DPP_Assumption213
import Definitions.Def_RiskDistMDP_DPP_H
import Definitions.Def_RiskDistMDP_DPP_MarkovPolicies
import Definitions.Def_RiskDistMDP_DPP_IsLinf

set_option autoImplicit false

open MeasureTheory Filter Set Topology

namespace RiskDistMDP.DPP

/-- **Lemma 3.2** (arXiv:2203.09612v4, p.15). Under Assumption 2.13 (i), (iii), (iv), for every
`v ∈ ℓ^∞(𝕏, ℬ(𝕏))` the map `(x, λ) ↦ G^λ_t v(x)` is `ℬ(𝕏) ⊗ ℰ(Λ)`-measurable; consequently
`x ↦ H^𝔭_t v(x)` is `ℬ(𝕏)`-measurable for every `𝔭 ∈ Π`.

**Formalization Note** `ℰ(Λ)` is Mathlib's (Giry) σ-algebra on `ProbabilityMeasure 𝔸`. The maps
are `EReal`-valued; their values are finite by Lemma 3.1, so measurability into `EReal` is
measurability into `ℝ`. -/
theorem lemma_3_2 {𝕏 𝔸 : Type*} [TopologicalSpace 𝕏] [PolishSpace 𝕏] [MeasurableSpace 𝕏] [BorelSpace 𝕏]
    [TopologicalSpace 𝔸] [PolishSpace 𝔸] [MeasurableSpace 𝔸] [BorelSpace 𝔸]
    (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (b : ℕ → ℝ) (hi : A213i R.toBorelMDP)
    (hiii : A213iii R.σ) (hiv : A213iv R.toBorelMDP b)
    (t : ℕ) (ht : 1 ≤ t) (v : 𝕏 → ℝ) (hv : IsLinf v) :
    Measurable (fun p : 𝕏 × ProbabilityMeasure 𝔸 => G R t p.2 v p.1) ∧
    ∀ 𝔭 ∈ MarkovPolicies R.toBorelMDP, Measurable (fun x => H R 𝔭 t v x) := by sorry

end RiskDistMDP.DPP

