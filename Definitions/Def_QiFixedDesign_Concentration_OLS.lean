import Mathlib

open MeasureTheory Matrix Filter Topology
open scoped ENNReal

namespace QiFixedDesign.Concentration

noncomputable def ols {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ)
    (Y : Fin N → ℝ) : Fin p → ℝ :=
  (X.transpose * X)⁻¹ *ᵥ (X.transpose *ᵥ Y)

end QiFixedDesign.Concentration
