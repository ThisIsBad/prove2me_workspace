import Mathlib
import Definitions.Def_StaticCalendar_deltaAPX

open MeasureTheory

namespace StaticCalendar

open Filter Topology in
/-- Proposition EC.1, limit clause, arXiv:1811.01077v5, pp.ec14–ec15, corrected: for real `b ≥ 1`
the limit `lim_{T→∞} Δ^{APX}` exists, it is at least `1 - ⌊b⌋^⌊b⌋ e^{-⌊b⌋}/⌊b⌋! ≥ 1 - 1/e`, and it
equals `1 - b^b e^{-b}/b!` when `b` is a positive integer.

**Formalization Note.** The printed equality at `⌊b⌋` is false for non-integral `b`: at `b = 1.5`
the limit is `E[min{Pois(1.5),1.5}]/1.5 = 0.66530`, not `1 - 1/e = 0.63212`. -/
theorem prop_EC_1_limit (b : ℝ) (hb : 1 ≤ b) :
    ∃ L : ℝ, Tendsto (fun T : ℕ => deltaAPX T b) atTop (𝓝 L) ∧
      1 - (⌊b⌋₊ : ℝ) ^ ⌊b⌋₊ * Real.exp (-(⌊b⌋₊ : ℝ)) / (⌊b⌋₊.factorial : ℝ) ≤ L ∧
      1 - Real.exp (-1) ≤ L ∧
      ∀ k : ℕ, b = k → L = 1 - (k : ℝ) ^ k * Real.exp (-(k : ℝ)) / (k.factorial : ℝ) := by sorry

end StaticCalendar

