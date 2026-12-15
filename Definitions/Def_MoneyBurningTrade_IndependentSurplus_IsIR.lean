import Definitions.Def_MoneyBurningTrade_IndependentSurplus_Model

open MeasureTheory

set_option autoImplicit false

namespace MoneyBurningTrade.IndependentSurplus

/-- Definition 3.2: participation at every profile, relative to no trade. -/
def IsIR (T : Set ℝ) (M : SecondBestBT.Mechanism) : Prop :=
  ∀ s ∈ T, ∀ b ∈ T,
    0 ≤ b * M.x (s, b) - M.pB (s, b) ∧
    0 ≤ M.pS (s, b) - s * M.x (s, b)

end MoneyBurningTrade.IndependentSurplus
