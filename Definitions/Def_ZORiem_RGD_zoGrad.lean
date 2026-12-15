import Mathlib
import Definitions.Def_ProjLikeRetr_Retractor_tangentBundle

namespace ZORiem.RGD

open ProjLikeRetr.Retractor

/-- Definition 2.6, p. 7: the projected direction `u = P u₀ ∈ T_xM`, where `P` is the orthogonal
projection onto `T_xM`. -/
noncomputable def dir {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) (x u₀ : E) : E :=
  (tangentSpace M x).starProjection u₀

/-- Definition 2.6, (2.5), p. 7: the zeroth-order Riemannian gradient estimator
`g_µ(x) = ((f(R_x(µ P u₀)) - f(x)) / µ) P u₀`, as a function of the draw `u₀ ∈ E`. -/
noncomputable def zoGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) (R : E → E → E) (f : E → ℝ) (mu : ℝ) (x u₀ : E) : E :=
  ((f (R x (mu • dir M x u₀)) - f x) / mu) • dir M x u₀

end ZORiem.RGD
