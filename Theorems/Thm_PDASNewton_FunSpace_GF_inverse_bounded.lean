import Mathlib
import Definitions.Def_PDASNewton_FunSpace_Setting

namespace PDASNewton.FunSpace

open MeasureTheory
open scoped ENNReal

/-- Proof of Theorem 4.1, p. 23: under (H1), (H2), the operators
`G_F(z) = β I + G_m(C z - f + β ψ) C` (`δ = 1`) are invertible on `L²` with inverses bounded
uniformly in `z`: for all `z, g ∈ L²` the equation `G_F(z) h = g` has exactly one solution
`h ∈ L²`, and it satisfies `‖h‖ ≤ M ‖g‖` with `M` independent of `z` and `g`. -/
theorem GF_inverse_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 2 < q)
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hA_sa : ∀ u v : Lp ℝ 2 μ, inner ℝ (A u) v = inner ℝ u (A v))
    (γ : ℝ) (hγ : 0 < γ) (hH1 : ∀ y : Lp ℝ 2 μ, γ * ‖y‖ ^ 2 ≤ inner ℝ (A y) y)
    (β : ℝ) (hβ : 0 < β) (C : Lp ℝ 2 μ →L[ℝ] Lp ℝ q μ)
    (hAC : ∀ y : Lp ℝ 2 μ, (A y : α → ℝ) =ᵐ[μ] fun x => C y x + β * y x)
    (f ψ : Lp ℝ 2 μ) (hf : MemLp (f : α → ℝ) q μ) (hψ : MemLp (ψ : α → ℝ) q μ) :
    ∃ M : ℝ, ∀ z g : Lp ℝ 2 μ,
      (∃! h : Lp ℝ 2 μ,
        ∀ᵐ x ∂μ, β * h x + gm 1 (C z x - f x + β * ψ x) * C h x = g x) ∧
      ∀ h : Lp ℝ 2 μ,
        (∀ᵐ x ∂μ, β * h x + gm 1 (C z x - f x + β * ψ x) * C h x = g x) →
        ‖h‖ ≤ M * ‖g‖ := by sorry

end PDASNewton.FunSpace

