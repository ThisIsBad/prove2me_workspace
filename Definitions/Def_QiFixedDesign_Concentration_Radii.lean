import Mathlib
import Definitions.Def_QiFixedDesign_Concentration_Design
import Definitions.Def_QiFixedDesign_Concentration_LightTail

open MeasureTheory Matrix Filter Topology
open scoped ENNReal

namespace QiFixedDesign.Concentration

noncomputable def radiusOne (a c₁ c₂ η : ℝ) (N : ℕ) : ℝ :=
  if Real.log (c₁ / η) / c₂ ≤ (N : ℝ) then
    (Real.log (c₁ / η) / (c₂ * N)) ^ (1 / 2 : ℝ)
  else (Real.log (c₁ / η) / (c₂ * N)) ^ (1 / a)

noncomputable def radiusTwo (p : ℕ) (κ η : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt ((p : ℝ) * κ / N) / η

noncomputable def radiusThree {p : ℕ} (x : ℕ → Fin p → ℝ)
    (c : Fin p → ℝ) (κ η : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (κ * (c ⬝ᵥ ((gram x N)⁻¹ *ᵥ c)) / η)

noncomputable def radiusSum {p : ℕ} (x : ℕ → Fin p → ℝ)
    (c : Fin p → ℝ) (a A c₁ c₂ η : ℝ) (N : ℕ) : ℝ :=
  radiusOne a c₁ c₂ (η / 3) N + radiusTwo p (kappa a A) (η / 3) N +
    radiusThree x c (kappa a A) (η / 3) N

end QiFixedDesign.Concentration
