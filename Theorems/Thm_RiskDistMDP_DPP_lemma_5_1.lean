import Mathlib
import Definitions.Def_RiskDistMDP_DPP_Assumption213
import Definitions.Def_RiskDistMDP_DPP_MarkovPolicies
import Definitions.Def_RiskDistMDP_DPP_JpolInf

set_option autoImplicit false

open MeasureTheory Filter Set Topology

namespace RiskDistMDP.DPP

/-- **Lemma 5.1** (arXiv:2203.09612v4, p.21). Suppose `γ ∈ [0,1)` and `(σ_{t,x})` is normalized. Under
Assumption 2.13 (iv), for every `𝔭 ∈ Π`, `(J^𝔭_{0,T})_{T∈ℕ}` converges and `(J^𝔭_{t,T})_{T}` converges
uniformly for `t ∈ ℕ`. Moreover `J^𝔭_{t,∞} = H^𝔭_t J^𝔭_{t+1,∞}` for `t ∈ ℕ` and
`J^𝔭_{0,∞} = H₀ J^𝔭_{1,∞}` (5.3), and `sup_{t∈ℕ} ‖J^𝔭_{t,∞}‖_∞ ≤ b/(1−γ)`.

**Formalization Note** `b` is one constant for all `t` (the page's `b/(1−γ)` presupposes it). The
time-0 convergence is in `EReal`. -/
theorem lemma_5_1 {𝕏 𝔸 : Type*} [TopologicalSpace 𝕏] [PolishSpace 𝕏] [MeasurableSpace 𝕏] [BorelSpace 𝕏]
    [TopologicalSpace 𝔸] [PolishSpace 𝔸] [MeasurableSpace 𝔸] [BorelSpace 𝔸]
    (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (hγ : R.γ < 1) (hnorm : R.Normalized) (b : ℝ)
    (hiv : A213iv R.toBorelMDP (fun _ => b))
    (𝔭 : ℕ → 𝕏 → ProbabilityMeasure 𝔸) (h𝔭 : 𝔭 ∈ MarkovPolicies R.toBorelMDP) :
    (∃ l : EReal, Tendsto (fun T => Jpol0 R 𝔭 T) atTop (𝓝 l)) ∧
    (∀ t, 1 ≤ t → TendstoUniformly (fun T x => Jpol R 𝔭 T t x) (JpolInf R 𝔭 t) atTop) ∧
    (∀ t, 1 ≤ t → ∀ x, ((JpolInf R 𝔭 t x : ℝ) : EReal) = H R 𝔭 t (JpolInf R 𝔭 (t + 1)) x) ∧
    Jpol0Inf R 𝔭 = H0 R (JpolInf R 𝔭 1) ∧
    (∀ t, 1 ≤ t → ∀ x, |JpolInf R 𝔭 t x| ≤ b / (1 - R.γ)) := by sorry

end RiskDistMDP.DPP

