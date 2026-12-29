import Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P87

noncomputable section

open scoped ContDiff Manifold

namespace QAlgorithms.Papers.Independent.Intake100.P87

universe u v

/-- Lemma 2.3(a,b,c), PDF pp. 8–9: all unit, associativity, and inverse identities
hold for thin classes of the source's specified concatenations and reversals. -/
theorem thinPath_groupoidLaws (M : SmoothManifold.{u}) {x y : M.carrier}
    (gamma : PathExpression M x y) :
    pathClass (.compose gamma (.constant x)) = pathClass gamma ∧
    pathClass (.compose (.constant y) gamma) = pathClass gamma ∧
    (∀ {z w : M.carrier} (delta : PathExpression M y z) (eta : PathExpression M z w),
      pathClass (.compose (.compose eta delta) gamma) =
        pathClass (.compose eta (.compose delta gamma))) ∧
    pathClass (.compose gamma (.reverse gamma)) = pathClass (.constant y) ∧
    pathClass (.compose (.reverse gamma) gamma) = pathClass (.constant x) := by sorry

end QAlgorithms.Papers.Independent.Intake100.P87

end

