import Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P33

namespace QAlgorithms.Papers.Independent.Intake100.P33

open Set Filter Topology

universe u v w z

/-- Theorem J, PDF p. 9; proof PDF pp. 33–34. A C^r-regular real
locally convex C^r manifold embeds in the product indexed by its entire
point set. Positive finite orders and smooth order are allowed; analytic
order is not present. The target carries the product topology and the
canonical vector-space manifold structure. -/
theorem regularManifold_product_embedding
    {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E]
    {M : Type v} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (r : WithTop ℕ) (hr : (1 : WithTop ℕ) ≤ r)
    (hAtlas : MaximalRealCrAtlas (E := E) (M := M) r)
    (hRegular : RealCrRegular (E := E) (M := M) r) :
    ∃ theta : M → (M → E × ℝ),
      RealCrEmbedding (E := E) (F := M → E × ℝ) r theta := by sorry

end QAlgorithms.Papers.Independent.Intake100.P33

