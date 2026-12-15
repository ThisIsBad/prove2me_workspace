import Mathlib
import Definitions.Def_PDASNewton_FunSpace_Setting

namespace PDASNewton.FunSpace

open MeasureTheory
open scoped ENNReal

/-- Proof of Theorem 4.1, p. 23: under (H2) with `q > 2` and `f, ψ ∈ L^q`, the reduced map
`F(y) = β y - β ψ + max(0, C y - f + β ψ)` is slantly differentiable on `L²` with slanting
function `G_F(y + h) = β I + G_m(C y - f + β ψ + C h) C`, `δ = 1` in (4.1). Since the `β`-terms
cancel, (A) reduces to the nonlinear term, stated here with `w = C y - f + β ψ`:
`‖max(0, w + C h) - max(0, w) - G_m(w + C h)(C h)‖_{L²} = o(‖h‖_{L²})`. -/
theorem reduced_map_slant_differentiable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 2 < q)
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (β : ℝ) (hβ : 0 < β) (C : Lp ℝ 2 μ →L[ℝ] Lp ℝ q μ)
    (hAC : ∀ y : Lp ℝ 2 μ, (A y : α → ℝ) =ᵐ[μ] fun x => C y x + β * y x)
    (f ψ : Lp ℝ 2 μ) (hf : MemLp (f : α → ℝ) q μ) (hψ : MemLp (ψ : α → ℝ) q μ)
    (y : Lp ℝ 2 μ) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ h : Lp ℝ 2 μ, ‖h‖ < η →
      eLpNorm (fun x =>
          max 0 ((C y x - f x + β * ψ x) + C h x) - max 0 (C y x - f x + β * ψ x) -
            gm 1 ((C y x - f x + β * ψ x) + C h x) * C h x) 2 μ ≤
        ENNReal.ofReal (ε * ‖h‖) := by sorry

end PDASNewton.FunSpace

