import Mathlib
import Definitions.Def_BlackScholesModel_Core

namespace IncInfoDebt.FallenAngel
open MeasureTheory

/-- The standard normal cumulative distribution function used in (D.3). -/
noncomputable abbrev N (x : ℝ) : ℝ := BlackScholesModel.stdNormalCDF x

/-- Positive volatility and positive information lag; the drift remains unrestricted. -/
def Standing (σ L : ℝ) : Prop := 0 < σ ∧ 0 < L

/-- The free Gaussian transition density over a horizon `h`, from `x` to `y`. -/
noncomputable def freeDensity (σ m h x y : ℝ) : ℝ :=
  1 / Real.sqrt (2 * Real.pi * σ ^ 2 * h) *
    Real.exp (-(1 / (2 * σ ^ 2 * h)) * (y - x - m * h) ^ 2)

/-- The free solution minus the image solution in (D.2), before the indicators. -/
noncomputable def killedKernel (σ m h x y : ℝ) : ℝ :=
  freeDensity σ m h x y -
    Real.exp (-(2 * x * m / σ ^ 2)) * freeDensity σ m h (-x) y

/-- The numerator of (D.1), including both indicators in (D.2). -/
noncomputable def killedDensity (σ m h x y : ℝ) : ℝ :=
  if 0 < y ∧ 0 < x then killedKernel σ m h x y else 0

/-- The no-default probability over a horizon `h` from `x`, as in (D.3) and (D.17). -/
noncomputable def survival (σ m h x : ℝ) : ℝ :=
  if 0 < x then
    N ((x + m * h) / Real.sqrt (σ ^ 2 * h)) -
      Real.exp (-(2 * x * m / σ ^ 2)) *
        N ((-x + m * h) / Real.sqrt (σ ^ 2 * h))
  else 0

/-- The Regime 4 conditional density (D.1), conditional on the lagged state and survival. -/
noncomputable def condDensity (σ m L a y : ℝ) : ℝ :=
  killedDensity σ m L a y / survival σ m L a

/-- The final quotient in (D.19); its right limit defines the default intensity. -/
noncomputable def hazardQuotient (σ m L a h : ℝ) : ℝ :=
  (1 / h) * ∫ y in Set.Ioi (0 : ℝ),
    (1 - survival σ m h y) * condDensity σ m L a y

end IncInfoDebt.FallenAngel
