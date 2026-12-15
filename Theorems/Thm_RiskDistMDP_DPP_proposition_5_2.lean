import Mathlib
import Definitions.Def_RiskDistMDP_DPP_Assumption213
import Definitions.Def_RiskDistMDP_DPP_MarkovPolicies
import Definitions.Def_RiskDistMDP_DPP_JpolInf
import Definitions.Def_RiskDistMDP_DPP_polSeqOp
import Definitions.Def_RiskDistMDP_DPP_IsLinf

set_option autoImplicit false

open MeasureTheory Filter Set Topology

namespace RiskDistMDP.DPP

/-- **Proposition 5.2** (arXiv:2203.09612v4, p.22). Suppose `γ ∈ [0,1)` and `(σ_{t,x})` is normalized.
Under Assumption 2.13 (iv), for every Markovian policy `𝔭 ∈ Π`, `ℌ^𝔭` is a `γ`-contraction on
`ℓ^∞(ℕ; 𝕏, ℬ(𝕏))`, and `(J^𝔭_{t,∞})_{t∈ℕ}` is the unique fixed point of `ℌ^𝔭`.

**Formalization Note** "`γ`-contraction on `ℓ^∞(ℕ; 𝕏, ℬ(𝕏))`" is written as: `ℌ^𝔭` maps the bounded
measurable sequences into themselves (with finite values of `H^𝔭_t`), and
`|(ℌ^𝔭𝔳)_t(x) − (ℌ^𝔭𝔴)_t(x)| ≤ γc` whenever `|v_t − w_t| ≤ c` for all `t ∈ ℕ` (i.e.
`‖ℌ^𝔭𝔳 − ℌ^𝔭𝔴‖_∞ ≤ γ‖𝔳 − 𝔴‖_∞`), with `γ < 1`. "Unique fixed point" is: `(J^𝔭_{t,∞})` is in the
space, is a fixed point, and every fixed point in the space equals it. The page's
`v_t : (𝕏, ℬ(ℝ)) → (ℝ, ℬ(ℝ))` is read as `ℬ(𝕏)`-measurable. -/
theorem proposition_5_2 {𝕏 𝔸 : Type*} [TopologicalSpace 𝕏] [PolishSpace 𝕏] [MeasurableSpace 𝕏] [BorelSpace 𝕏]
    [TopologicalSpace 𝔸] [PolishSpace 𝔸] [MeasurableSpace 𝔸] [BorelSpace 𝔸]
    (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (hγ : R.γ < 1) (hnorm : R.Normalized) (b : ℝ)
    (hiv : A213iv R.toBorelMDP (fun _ => b))
    (𝔭 : ℕ → 𝕏 → ProbabilityMeasure 𝔸) (h𝔭 : 𝔭 ∈ MarkovPolicies R.toBorelMDP) :
    (∀ v : ℕ → 𝕏 → ℝ, IsLinfSeq v → IsLinfSeq (polSeqOp R 𝔭 v) ∧
      ∀ t, 1 ≤ t → ∀ x, H R 𝔭 t (v (t + 1)) x ≠ ⊤ ∧ H R 𝔭 t (v (t + 1)) x ≠ ⊥) ∧
    (∀ v w : ℕ → 𝕏 → ℝ, IsLinfSeq v → IsLinfSeq w → ∀ c : ℝ,
      (∀ t, 1 ≤ t → ∀ x, |v t x - w t x| ≤ c) →
      ∀ t, 1 ≤ t → ∀ x, |polSeqOp R 𝔭 v t x - polSeqOp R 𝔭 w t x| ≤ R.γ * c) ∧
    IsLinfSeq (JpolInf R 𝔭) ∧
    (∀ t, 1 ≤ t → polSeqOp R 𝔭 (JpolInf R 𝔭) t = JpolInf R 𝔭 t) ∧
    (∀ v : ℕ → 𝕏 → ℝ, IsLinfSeq v → (∀ t, 1 ≤ t → polSeqOp R 𝔭 v t = v t) →
      ∀ t, 1 ≤ t → v t = JpolInf R 𝔭 t) := by sorry

end RiskDistMDP.DPP

