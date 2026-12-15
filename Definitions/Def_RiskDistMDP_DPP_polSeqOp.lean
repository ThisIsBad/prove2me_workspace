import Mathlib
import Definitions.Def_RiskDistMDP_DPP_H

set_option autoImplicit false

open MeasureTheory

namespace RiskDistMDP.DPP

/-- The operator `ℌ^𝔭 𝔳 := (H^𝔭_t v_{t+1})_{t∈ℕ}` on sequences `𝔳 = (v_t)_{t∈ℕ}`
(arXiv:2203.09612v4, p.22).

**Formalization Note** Real-valued through `.toReal` of `H^𝔭_t`; Proposition 5.2
(`proposition_5_2`) states that these values are finite. Index `0` is unused. -/
noncomputable def polSeqOp {𝕏 𝔸 : Type*} [MeasurableSpace 𝕏] [MeasurableSpace 𝔸] (R : RiskMDP 𝕏 𝔸)
    (𝔭 : ℕ → 𝕏 → ProbabilityMeasure 𝔸) (v : ℕ → 𝕏 → ℝ) (t : ℕ) (x : 𝕏) : ℝ :=
  (H R 𝔭 t (v (t + 1)) x).toReal

end RiskDistMDP.DPP
