import Mathlib
import Definitions.Def_PDASNewton_FunSpace_Setting

namespace PDASNewton.FunSpace

open MeasureTheory Filter Topology
open scoped ENNReal

/-- Theorem 4.1, p. 15, with the initialisation the proof uses (pp. 22–23): `c = β` and
`λ⁰ = f - A y⁰` (the page prints `λ⁰ = β(y⁰ - ψ)`, which the proof does not support). -/
theorem theorem_4_1 {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 2 < q)
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hA_sa : ∀ u v : Lp ℝ 2 μ, inner ℝ (A u) v = inner ℝ u (A v))
    (γ : ℝ) (hγ : 0 < γ) (hH1 : ∀ y : Lp ℝ 2 μ, γ * ‖y‖ ^ 2 ≤ inner ℝ (A y) y)
    (β : ℝ) (hβ : 0 < β) (C : Lp ℝ 2 μ →L[ℝ] Lp ℝ q μ)
    (hAC : ∀ y : Lp ℝ 2 μ, (A y : α → ℝ) =ᵐ[μ] fun x => C y x + β * y x)
    (f ψ : Lp ℝ 2 μ) (hf : MemLp (f : α → ℝ) q μ) (hψ : MemLp (ψ : α → ℝ) q μ)
    (ystar lamstar : Lp ℝ 2 μ) (hsol : IsSolution A f ψ β ystar lamstar) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y lam : ℕ → Lp ℝ 2 μ, IsRun A f ψ β y lam →
      lam 0 = f - A (y 0) → ‖y 0 - ystar‖ < ρ →
      PDASNewton.Local.ConvergesSuperlinearly (fun k => (y k, lam k)) (ystar, lamstar) := by sorry

end PDASNewton.FunSpace

