import Mathlib
import Definitions.Def_RiskDistMDP_DPP_RiskMDP

set_option autoImplicit false

open MeasureTheory

namespace RiskDistMDP.DPP

/-- The law `P̃^v_0` of arXiv:2203.09612v4, (3.1), p.14: the distribution of `γ v(Y)` with
`Y ∼ μ`.

**Formalization Note** The page writes `Y ∼ ξ₁`; `ξ₁` is defined nowhere, and is read as `μ`, the
law of `X₁` (Assumption 2.11 (i)) — reading R3. -/
noncomputable def lawH0 {𝕏 𝔸 : Type*} [MeasurableSpace 𝕏] [MeasurableSpace 𝔸] (R : RiskMDP 𝕏 𝔸)
    (v : 𝕏 → ℝ) : Measure ℝ :=
  (R.μ : Measure 𝕏).map fun y => R.γ * v y

/-- The functional `H₀ v := σ₀(P̃^v_0)` of arXiv:2203.09612v4, (3.1), p.14.

**Formalization Note** The page types it `ℓ^∞(𝕏, ℬ(𝕏)) → ℝ`; it is kept in `EReal` because
`σ₀` is not covered by Assumption 2.6 and may take the value `+∞` (correction C5). -/
noncomputable def H0 {𝕏 𝔸 : Type*} [MeasurableSpace 𝕏] [MeasurableSpace 𝔸] (R : RiskMDP 𝕏 𝔸)
    (v : 𝕏 → ℝ) : EReal :=
  R.σ0 (lawH0 R v)

end RiskDistMDP.DPP
