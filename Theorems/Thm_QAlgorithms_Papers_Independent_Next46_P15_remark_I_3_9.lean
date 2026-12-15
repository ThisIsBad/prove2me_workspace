import Definitions.Def_QAlgorithms_Papers_Independent_Next46_P15

noncomputable section

namespace QAlgorithms.Papers.Independent.Next46.P15

open Set Filter Topology

open scoped BigOperators

universe u v w z

/-- Remark I.3.9, PDF p.17: the explicit smooth polynomial local
diffeomorphism, its inverse branch, differential, and discontinuous covector
pullback for every Hausdorff vector topology on the dual. -/
theorem remark_I_3_9
    {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E]
    (hNonNormable : ¬ IsNormableLC E)
    (alpha : E →L[ℝ] ℝ) (hAlpha : alpha ≠ 0) :
    let U : Set E := {x | -(1 / 2 : ℝ) < alpha x}
    let V : Set E := {y | -(1 / 4 : ℝ) < alpha y}
    IsMBSmoothOn Set.univ (cotangentExample alpha) ∧
    (∀ x v : E, directionalDerivative (cotangentExample alpha) x v =
      (1 + alpha x) • v + alpha v • x) ∧
    (∀ x : E, alpha x ≠ -1 → alpha x ≠ -(1 / 2 : ℝ) →
      ∃ A : E ≃L[ℝ] E, ∀ v : E,
        A v = directionalDerivative (cotangentExample alpha) x v) ∧
    (IsOpen U ∧ (0 : E) ∈ U ∧ IsOpen V ∧ (0 : E) ∈ V ∧
      Set.MapsTo (cotangentExample alpha) U V ∧
      Set.MapsTo (cotangentExampleInverse alpha) V U ∧
      (∀ x ∈ U, cotangentExampleInverse alpha (cotangentExample alpha x) = x) ∧
      (∀ y ∈ V, cotangentExample alpha (cotangentExampleInverse alpha y) = y) ∧
      IsMBSmoothOn V (cotangentExampleInverse alpha)) ∧
    (∀ (x : E) (ell : E →L[ℝ] ℝ) (v : E),
      cotangentExamplePullback alpha x ell v =
        ell (directionalDerivative (cotangentExample alpha) x v)) ∧
    (∀ tau : TopologicalSpace (E →L[ℝ] ℝ),
      letI : TopologicalSpace (E →L[ℝ] ℝ) := tau
      IsTopologicalAddGroup (E →L[ℝ] ℝ) → ContinuousSMul ℝ (E →L[ℝ] ℝ) →
        T2Space (E →L[ℝ] ℝ) →
        ¬ Continuous (fun p : U × (E →L[ℝ] ℝ) =>
          cotangentExamplePullback alpha p.1.val p.2)) := by sorry

end QAlgorithms.Papers.Independent.Next46.P15

end

