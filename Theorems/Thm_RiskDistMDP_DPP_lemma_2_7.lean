import Mathlib
import Definitions.Def_RiskDistMDP_DPP_IsInfoSetting
import Definitions.Def_RiskDistMDP_DPP_Assumption26
import Definitions.Def_RiskDistMDP_DPP_drm

set_option autoImplicit false

open MeasureTheory Filter Set Topology

namespace RiskDistMDP.DPP

/-- **Lemma 2.7** (arXiv:2203.09612v4, p.9; corrected: `b_r` inside the sum). Let `ℨ = (Z_t)_{t∈ℕ₀}`
be bounded random variables and `t, T ∈ ℕ` with `0 < t < T`. Then `(x, ω) ↦ ς^{𝔛,γ}_{t,x,T}(ℨ)(ω)` is
`ℬ(𝕏) ⊗ 𝒰_t`-measurable and `‖W^T_t‖_∞ ≤ Σ_{r=t}^T γ^{r−t}(b_r + ‖Z_r‖_∞)`; if `(σ_{t,x})` is
normalized, `‖W^T_t‖_∞ ≤ Σ_{r=t}^T γ^{r−t}‖Z_r‖_∞`.

**Formalization Note** The page prints `b_t` inside the sum; with `𝕏` a singleton, `T = t+1`,
`Z ≡ 0`, `γ = 1`, `σ_{t,x}` the mean and `σ_{T,x}` the mean plus `5`, `W^T_t = 5` while the printed
bound is `0`. `‖Z_r‖_∞` enters through any `c r` with `|Z_r| ≤ c r` a.s. (taking `c r = ‖Z_r‖_∞` gives
the printed form). The second conjunct (the values `ς_{t+1,x,T}` are finite, so `W^T_t` is a real
random variable) is implicit on the page. -/
theorem lemma_2_7 {𝕏 : Type*} [TopologicalSpace 𝕏] [PolishSpace 𝕏] [MeasurableSpace 𝕏] [BorelSpace 𝕏]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (ℱ 𝒢 : ℕ → MeasurableSpace Ω) (hinfo : IsInfoSetting Pr ℱ 𝒢)
    (σ : ℕ → 𝕏 → Measure ℝ → EReal) (hσ : ∀ t, 1 ≤ t → ∀ x, IsDistRiskMeasure (σ t x))
    (hmeas : SigmaMeasurable σ) (bσ : ℕ → ℝ) (hb : SigmaBounded σ bσ)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (𝔛 : ℕ → Ω → 𝕏) (h𝔛 : ∀ t, 1 ≤ t → Measurable[ℱ t] (𝔛 t))
    (Z : ℕ → Ω → ℝ) (hZ : ∀ t, Measurable (Z t)) (c : ℕ → ℝ) (hc : ∀ t, ∀ᵐ ω ∂Pr, |Z t ω| ≤ c t)
    (t T : ℕ) (ht : 0 < t) (htT : t < T) :
    Measurable[@Prod.instMeasurableSpace 𝕏 Ω _ (decInfo ℱ 𝒢 t)]
        (fun p : 𝕏 × Ω => drm σ γ Pr (decInfo ℱ 𝒢) 𝔛 Z T t p.1 p.2) ∧
    (∀ᵐ ω ∂Pr, ∀ x, drm σ γ Pr (decInfo ℱ 𝒢) 𝔛 Z T (t + 1) x ω ≠ ⊤ ∧ drm σ γ Pr (decInfo ℱ 𝒢) 𝔛 Z T (t + 1) x ω ≠ ⊥) ∧
    (∀ᵐ ω ∂Pr, |drmW σ γ Pr (decInfo ℱ 𝒢) 𝔛 Z T t ω| ≤
      ∑ r ∈ Finset.Icc t T, γ ^ (r - t) * (bσ r + c r)) ∧
    (FamilyNormalized σ → ∀ᵐ ω ∂Pr, |drmW σ γ Pr (decInfo ℱ 𝒢) 𝔛 Z T t ω| ≤
      ∑ r ∈ Finset.Icc t T, γ ^ (r - t) * c r) := by sorry

end RiskDistMDP.DPP

