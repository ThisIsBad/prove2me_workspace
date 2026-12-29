import Mathlib
import Definitions.Def_AssocRealizations_SantosFan_Setting

namespace AssocRealizations.SantosFan

open ChvatalArtGallery.FanPartition

/-- Lemma 5.3 with assertion (2) of §5.1 (p. 20): if the triangulations `T₁` and `T₂` differ by
a flip removing `v₁` and inserting `v₂`, there is a linear dependence among the vectors of
`T₁ ∪ T₂` whose coefficients at `v₁` and `v₂` have the same sign and are nonzero (normalized to
be positive). -/
theorem lemma_5_3 (n : ℕ) (T₀ T₁ T₂ : Finset (Sym2 (Fin (n + 3)))) (v₁ v₂ : Sym2 (Fin (n + 3)))
    (h₀ : IsTriangulation (n + 3) T₀) (h₁ : IsTriangulation (n + 3) T₁)
    (h₂ : IsTriangulation (n + 3) T₂) (h₁₂ : T₁ \ T₂ = {v₁}) (h₂₁ : T₂ \ T₁ = {v₂}) :
    ∃ c : Sym2 (Fin (n + 3)) → ℝ,
      ∑ e ∈ T₁ ∪ T₂, c e • AssocRealizations.TypesMeet.santosVec T₀ e = 0 ∧ 0 < c v₁ ∧ 0 < c v₂ := by sorry

end AssocRealizations.SantosFan

