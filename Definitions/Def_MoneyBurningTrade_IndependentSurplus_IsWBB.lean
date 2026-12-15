import Definitions.Def_MoneyBurningTrade_IndependentSurplus_Model

open MeasureTheory

set_option autoImplicit false

namespace MoneyBurningTrade.IndependentSurplus

/-- Definition 3.3: weak budget balance at every report profile, not ex ante. -/
def IsWBB (T : Set ℝ) (M : SecondBestBT.Mechanism) : Prop :=
  ∀ s ∈ T, ∀ b ∈ T, M.pS (s, b) ≤ M.pB (s, b)

/-- The bounded transfer chain (9), specialized to [0,1]. This is a conclusion,
not an extra admissibility assumption. -/
def TransferBounds (M : SecondBestBT.Mechanism) : Prop :=
  ∀ s ∈ reportInterval, ∀ b ∈ reportInterval,
    0 ≤ s * M.x (s, b) ∧ s * M.x (s, b) ≤ M.pS (s, b) ∧
    M.pS (s, b) ≤ M.pB (s, b) ∧ M.pB (s, b) ≤ b * M.x (s, b) ∧
    b * M.x (s, b) ≤ 1

end MoneyBurningTrade.IndependentSurplus
