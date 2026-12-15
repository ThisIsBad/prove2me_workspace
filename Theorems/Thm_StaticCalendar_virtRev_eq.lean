import Mathlib
import Definitions.Def_StaticCalendar_IsLPFeasible
import Definitions.Def_StaticCalendar_virtRev

open MeasureTheory

namespace StaticCalendar

/-- Step 2, arXiv:1811.01077v5, p.ec13: under the virtual calendar "the total sales of inventory `i`
is a sum of `T` trials of independent random variables `Qᵢ`, truncated by the starting inventory
`bᵢ`", so its revenue is `Σᵢ p_{C,i} E[min{Σₜ Qᵢ(ξₜ), bᵢ}]`, with `Qᵢ` as in (EC.7). -/
theorem virtRev_eq {n m T : ℕ} (I : DemandModel n m) (b : Fin n → ℝ) (x : Assortment n m → ℝ)
    (hx : IsLPFeasible I T b x) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (k : ℕ) :
    virtRev I x c k =
      ∑ i, pC I x i * ∫ ω, min (∑ t, ω t) (c i) ∂(Measure.pi fun _ : Fin k => nuItem I x i) := by sorry

end StaticCalendar

