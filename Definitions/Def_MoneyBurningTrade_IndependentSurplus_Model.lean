import Mathlib
import Definitions.Def_SecondBestBT_Mechanism

open MeasureTheory

set_option autoImplicit false

namespace MoneyBurningTrade.IndependentSurplus

/-- The common report interval used by the witnesses in §4.1–4.2. -/
def reportInterval : Set ℝ := Set.Icc 0 1

/-- A randomized direct mechanism on an arbitrary common report set, §3.1 p.13.
Only restrictions to the actual report domain must be Borel measurable.
The three real functions are expected allocation and transfers, with seller first. -/
def IsMechanism (T : Set ℝ) (M : SecondBestBT.Mechanism) : Prop :=
  Measurable (fun p : T × T => M.x (p.1, p.2)) ∧
  Measurable (fun p : T × T => M.pB (p.1, p.2)) ∧
  Measurable (fun p : T × T => M.pS (p.1, p.2)) ∧
  ∀ s ∈ T, ∀ b ∈ T, 0 ≤ M.x (s, b) ∧ M.x (s, b) ≤ 1

end MoneyBurningTrade.IndependentSurplus
