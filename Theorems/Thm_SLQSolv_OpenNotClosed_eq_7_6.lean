import Mathlib
import Definitions.Def_SLQSolv_OpenNotClosed_Examples

open MeasureTheory Set Filter Topology
open scoped NNReal Matrix

namespace SLQSolv.OpenNotClosed

/-- (7.5)–(7.6), p. 2305: for `ε > 0` the Riccati equation of Example 7.1 with `R` replaced by
`R + εI` (the cost (7.4)) reads `Ṗ_ε = (2/ε)P_ε²`, `P_ε(1) = 1`; its unique solution on `[0, 1]` is
`P_ε(t) = ε/(ε + 2 − 2t)`, and this solution is strongly regular. -/
theorem eq_7_6 {Ω : Type*} (ε : ℝ) (hε : 0 < ε) :
    let Pε : ℝ≥0 → Matrix (Fin 1) (Fin 1) ℝ := fun s => !![ε / (ε + 2 - 2 * (s : ℝ))]
    (∀ (P : ℝ≥0 → Matrix (Fin 1) (Fin 1) ℝ) (s : ℝ≥0),
      riccatiRhs ((ex71 (Ω := Ω)).addR ε) P s = !![-((2 / ε) * P s 0 0 ^ 2)]) ∧
    IsStronglyRegular ((ex71 (Ω := Ω)).addR ε) Pε ∧
    ∀ P, IsRiccatiSol ((ex71 (Ω := Ω)).addR ε) P → ∀ s, s ≤ 1 → P s = Pε s := by sorry

end SLQSolv.OpenNotClosed

