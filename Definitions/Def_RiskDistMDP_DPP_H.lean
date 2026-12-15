import Mathlib
import Definitions.Def_RiskDistMDP_DPP_G

set_option autoImplicit false

open MeasureTheory

namespace RiskDistMDP.DPP

/-- The policy operator `H^𝔭_t v(x) := G^{π_t(x)}_t v(x)` of arXiv:2203.09612v4, (3.4), p.15, for
`t ∈ ℕ` and a Markovian policy `𝔭 = (π_t)`. -/
noncomputable def H {𝕏 𝔸 : Type*} [MeasurableSpace 𝕏] [MeasurableSpace 𝔸] (R : RiskMDP 𝕏 𝔸)
    (𝔭 : ℕ → 𝕏 → ProbabilityMeasure 𝔸) (t : ℕ) (v : 𝕏 → ℝ) (x : 𝕏) : EReal :=
  G R t (𝔭 t x) v x

end RiskDistMDP.DPP
