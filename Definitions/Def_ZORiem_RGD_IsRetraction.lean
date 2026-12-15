import Mathlib
import Definitions.Def_ProjLikeRetr_Retractor_tangentBundle

namespace ZORiem.RGD

open ProjLikeRetr.Retractor

/-- Definition 2.4, p. 6, made global as Assumption 2.1 requires ("ρ_x = ∞", p. 6): for every
`x ∈ M`, the map `R_x = R x` restricted to the tangent space `T_xM` sends `T_xM` into `M`, satisfies
`R_x(0) = x`, is smooth on `T_xM`, and has differential at `0` equal to the inclusion `T_xM → E`
(the identity of `T_xM`). "Smooth" is `C^∞`, i.e. `((⊤ : ℕ∞) : WithTop ℕ∞)`
(not the analytic `ω = ⊤`). Values of `R x η` for `η ∉ T_xM` play no role. -/
def IsRetraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Set E) (R : E → E → E) : Prop :=
  ∀ x ∈ M, (∀ η ∈ tangentSpace M x, R x η ∈ M) ∧ R x 0 = x ∧
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun η : tangentSpace M x => R x η) ∧
    HasFDerivAt (fun η : tangentSpace M x => R x η) (tangentSpace M x).subtypeL 0

end ZORiem.RGD
