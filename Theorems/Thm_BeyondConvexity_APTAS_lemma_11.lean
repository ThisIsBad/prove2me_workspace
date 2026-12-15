import Definitions.Def_BeyondConvexity_APTAS_nfdh

namespace BeyondConvexity.APTAS

/-- Lemma 11, printed p.20 / PDF p.21. The maximum side is zero on the empty
input, which the actual shelf algorithm packs in zero bins. The entire numerator
2A + η is divided by 1 - η. The sides can be real, not merely rational. -/
theorem lemma_11 (sides : List ℝ)
    (hPositive : ∀ a ∈ sides, 0 < a)
    (hSmall : sides.foldl max 0 < 1) :
    SquarePacking sides (nfdh sides) ∧
      ((nfdh sides).bins : ℝ) ≤
        (2 * (sides.map (fun a => a ^ 2)).sum + sides.foldl max 0) /
          (1 - sides.foldl max 0) + 1 := by sorry

end BeyondConvexity.APTAS

