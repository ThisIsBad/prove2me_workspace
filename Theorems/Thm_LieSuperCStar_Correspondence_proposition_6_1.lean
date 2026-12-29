import Mathlib
import Definitions.Def_LieSuperCStar_Correspondence_Setting

noncomputable section
open MeasureTheory
open scoped Manifold ContDiff

namespace LieSuperCStar.Correspondence

/-- Proposition 6.1, p. 11: the represented crossed product extends uniquely and
    nondegenerately to its C*-completion. -/
theorem proposition_6_1
    {E G F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G]
    [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hc : HCPair E G F) (μ : Measure G) [μ.IsHaarMeasure]
    (π : UnitaryRep hc H) :
    ∃! Ψ : CStarAlg hc μ →⋆ₙₐ[ℂ] (H →L[ℂ] H),
      IsNondegenerate Ψ ∧ Corresponds π Ψ := by sorry

end LieSuperCStar.Correspondence

