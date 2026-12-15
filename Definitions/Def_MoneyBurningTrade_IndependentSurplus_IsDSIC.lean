import Definitions.Def_MoneyBurningTrade_IndependentSurplus_Model

open MeasureTheory

set_option autoImplicit false

namespace MoneyBurningTrade.IndependentSurplus

/-- Definition 3.1: pointwise dominant strategies in expectation over internal randomness.
Seller utility includes the value of retaining the good. All reports range over T. -/
def IsDSIC (T : Set ℝ) (M : SecondBestBT.Mechanism) : Prop :=
  (∀ b ∈ T, ∀ t ∈ T, ∀ r ∈ T,
    b * M.x (r, t) - M.pB (r, t) ≤ b * M.x (r, b) - M.pB (r, b)) ∧
  (∀ s ∈ T, ∀ r ∈ T, ∀ t ∈ T,
    M.pS (r, t) + s * (1 - M.x (r, t)) ≤
      M.pS (s, t) + s * (1 - M.x (s, t)))

end MoneyBurningTrade.IndependentSurplus
