import Mathlib
import Definitions.Def_SecondBestBT_Mechanism

open MeasureTheory

set_option autoImplicit false

namespace MoneyBurningTrade.IndependentSurplus.Supplement

/-- `λ = 1/(1 − e^(−t))`, equation (23), §5.1 p.32. -/
noncomputable def bdLambda (t : ℝ) : ℝ := 1 / (1 - Real.exp (-t))

/-- The buyer's law `F_b^t` of (23): density `λ e^(−z)` on `[0, t]`, zero elsewhere.
Probability normalization is left to theorems. -/
noncomputable def bdBuyerLaw (t : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc 0 t)).withDensity
    (fun z => ENNReal.ofReal (bdLambda t * Real.exp (-z)))

/-- The seller's law `F_s^t` of (23): density `λ e^(z−t)` on `[0, t]`, zero elsewhere.
Probability normalization is left to theorems. -/
noncomputable def bdSellerLaw (t : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc 0 t)).withDensity
    (fun z => ENNReal.ofReal (bdLambda t * Real.exp (z - t)))

/-- `A(r) = ∫_0^(t−r) x(v, v + r) dv`, equation (25), §5.1 p.32: the integral of the
trade probability over the profiles with gain from trade `r` (used for `r ∈ [0, t]`). -/
noncomputable def tradeMass (M : SecondBestBT.Mechanism) (t r : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..(t - r), M.x (v, v + r)

end MoneyBurningTrade.IndependentSurplus.Supplement
