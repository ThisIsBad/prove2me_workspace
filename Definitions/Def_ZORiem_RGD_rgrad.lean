import Mathlib
import Definitions.Def_ProjLikeRetr_Retractor_tangentBundle

namespace ZORiem.RGD

open ProjLikeRetr.Retractor

/-- (2.3), p. 7: the Riemannian gradient of `f` at `x` for the metric induced by the Euclidean inner
product, `grad f(x) = Proj_{T_xM}(∇f(x))`, the orthogonal projection of the Euclidean gradient onto
the tangent space `T_xM`. -/
noncomputable def rgrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) (f : E → ℝ) (x : E) : E :=
  (tangentSpace M x).starProjection (gradient f x)

end ZORiem.RGD
