import Mathlib
import Definitions.Def_MoneyBurningTrade_IndependentSurplus_Supplement_ExponentialLaws
import Definitions.Def_MoneyBurningTrade_IndependentSurplus_IsDSIC
import Definitions.Def_MoneyBurningTrade_IndependentSurplus_IsIR
import Definitions.Def_MoneyBurningTrade_IndependentSurplus_IsWBB
import Definitions.Def_SecondBestBT_gft

open MeasureTheory

set_option autoImplicit false

namespace MoneyBurningTrade.IndependentSurplus.Supplement

/-- Lemma 5.3, §5.1 p.32: for every `t ≥ 4` and every DSIC, IR, WBB mechanism `M` on
`[0, t]`, the gains-from-trade under the laws (23) are
`GFT_M(F_s × F_b) = λ² e^(−t) ∫_0^t r e^(−r) A(r) dr`, with `A` from (25). -/
theorem lemma_5_3 (t : ℝ) (ht : 4 ≤ t) (M : SecondBestBT.Mechanism)
    (hM : IsMechanism (Set.Icc 0 t) M) (hdsic : IsDSIC (Set.Icc 0 t) M)
    (hir : IsIR (Set.Icc 0 t) M) (hwbb : IsWBB (Set.Icc 0 t) M) :
    SecondBestBT.gft (bdSellerLaw t) (bdBuyerLaw t) M.x =
      bdLambda t ^ 2 * Real.exp (-t) *
        ∫ r in (0 : ℝ)..t, r * Real.exp (-r) * tradeMass M t r := by sorry

end MoneyBurningTrade.IndependentSurplus.Supplement

