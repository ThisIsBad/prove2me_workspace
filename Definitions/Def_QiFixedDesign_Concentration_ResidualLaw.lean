import Mathlib
import Definitions.Def_QiFixedDesign_Concentration_Design
import Definitions.Def_QiFixedDesign_Concentration_OLS
import Definitions.Def_QiFixedDesign_Concentration_Response
import Definitions.Def_WassersteinDRO_Duality_empiricalDistribution

open MeasureTheory Matrix Filter Topology
open scoped ENNReal

namespace QiFixedDesign.Concentration

noncomputable def residualLaw {p N : ℕ} (x : ℕ → Fin p → ℝ)
    (β₀ β : Fin p → ℝ) (ω : Fin N → ℝ) : Measure ℝ :=
  WassersteinDRO.Duality.empiricalDistribution (fun i => response x β₀ ω i - β ⬝ᵥ x i.val)

noncomputable def fittedResidualLaw {p N : ℕ} (x : ℕ → Fin p → ℝ)
    (β₀ : Fin p → ℝ) (ω : Fin N → ℝ) : Measure ℝ :=
  residualLaw x β₀ (ols (designMatrix x N) (response x β₀ ω)) ω

end QiFixedDesign.Concentration
