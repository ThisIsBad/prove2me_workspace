import Mathlib
import Definitions.Def_RiskDistMDP_DPP_BorelMDP
import Definitions.Def_RiskDistMDP_DPP_Assumption26

set_option autoImplicit false

open MeasureTheory

namespace RiskDistMDP.DPP

/-- The risk-averse model of arXiv:2203.09612v4, §2.4–§2.5, pp.8–13: the model data of a
`BorelMDP` together with the discount factor `γ` (p.9) and the risk measures `σ₀` and
`(σ_{t,x})_{(t,x) ∈ ℕ × 𝕏}` (§2.4, p.8).

**Formalization Note** `σ t x` is `σ_{t,x}`, a function on `Measure ℝ` with values in `EReal`
(see `IsDistRiskMeasure`); only `t ≥ 1` is used. -/
structure RiskMDP (𝕏 𝔸 : Type*) [MeasurableSpace 𝕏] [MeasurableSpace 𝔸] extends BorelMDP 𝕏 𝔸 where
  /-- the discount factor `γ` -/
  γ : ℝ
  /-- the risk measure `σ₀` at time `0` -/
  σ0 : Measure ℝ → EReal
  /-- the risk measures `σ_{t,x}` -/
  σ : ℕ → 𝕏 → Measure ℝ → EReal

/-- The standing assumptions of arXiv:2203.09612v4 on a `RiskMDP`: the model conditions
(`BorelMDP.Standing`), `γ ∈ [0, 1]` (p.9), `σ₀` and every `σ_{t,x}` satisfy Definition 2.3
(`IsRiskFamily`, §2.4, p.8), and Assumption 2.6 (p.8). -/
structure RiskMDP.Standing {𝕏 𝔸 : Type*} [MeasurableSpace 𝕏] [MeasurableSpace 𝔸]
    [TopologicalSpace 𝕏] [TopologicalSpace 𝔸] (R : RiskMDP 𝕏 𝔸) : Prop where
  model : R.toBorelMDP.Standing
  γ_nonneg : 0 ≤ R.γ
  γ_le_one : R.γ ≤ 1
  risk : IsRiskFamily R.σ0 R.σ
  assumption_2_6 : Assumption26 R.σ

/-- `(σ_{t,x})_{(t,x) ∈ ℕ × 𝕏}` is normalized (arXiv:2203.09612v4, p.9). Nothing is said about
`σ₀`. -/
def RiskMDP.Normalized {𝕏 𝔸 : Type*} [MeasurableSpace 𝕏] [MeasurableSpace 𝔸]
    (R : RiskMDP 𝕏 𝔸) : Prop :=
  FamilyNormalized R.σ

end RiskDistMDP.DPP
