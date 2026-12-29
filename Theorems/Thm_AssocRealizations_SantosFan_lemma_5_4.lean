import Mathlib
import Definitions.Def_AssocRealizations_SantosFan_Setting

namespace AssocRealizations.SantosFan

open ChvatalArtGallery.FanPartition

/-- Lemma 5.4 (p. 22), for fans whose rays are indexed by the diagonals of the `N`-gon and whose
maximal cones are the triangulations: if these cones form a complete simplicial fan, then the fan
is the normal fan of a polytope if and only if there is a weight `ω > 0` on the generators such
that every linear dependence of two adjacent maximal cones, positive on the two flipped
diagonals, has positive `ω`-weight. -/
theorem lemma_5_4 {N : ℕ} {ι : Type*} [Fintype ι] (v : Sym2 (Fin N) → (ι → ℝ))
    (hF : IsCompleteSimplicialFan v) :
    (∃ P : Set (ι → ℝ), IsNormalFanOf (AssocRealizations.TypesMeet.rayFan v) P) ↔
      ∃ ω : Sym2 (Fin N) → ℝ, WeightCondition v ω := by sorry

end AssocRealizations.SantosFan

