import Mathlib
import Definitions.Def_LieSuperCStar_Correspondence_Setting

noncomputable section
open MeasureTheory
open scoped Manifold ContDiff

namespace LieSuperCStar.Correspondence

/-- Proposition 3.2, p. 7: a bound independent of the unitary representation. -/
theorem proposition_3_2
    {E G F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G]
    [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hc : HCPair E G F) (μ : Measure G) [μ.IsHaarMeasure]
    (xs : List (SuperLie E G F)) (f : TestPair G)
    (hf₀ : IsTestFn (E := E) f.1) (hf₁ : IsTestFn (E := E) f.2) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : UnitaryRep hc H) (v : H),
        ‖genOp μ π xs f v‖ ≤ M * ‖v‖ := by sorry

end LieSuperCStar.Correspondence

