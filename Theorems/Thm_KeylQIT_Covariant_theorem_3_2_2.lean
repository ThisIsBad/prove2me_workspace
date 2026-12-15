import Mathlib
import Definitions.Def_KeylQIT_Channels_IsCompletelyPositive
import Definitions.Def_KeylQIT_Channels_IsStinespringDilation
import Definitions.Def_KeylQIT_Covariant_IsCovariant

open scoped Matrix Kronecker

namespace KeylQIT.Covariant

/-- **Theorem 3.2.2 (covariant Stinespring theorem)**, Keyl, *Fundamentals of Quantum Information
Theory*, arXiv:quant-ph/0202122v1, p. 33 (intertwining relation read with the trailing `V`, as in
(7.29)). Let `G` be an arbitrary group with finite-dimensional unitary representations
`π_j : G → U(H_j)` and `T : B(H₁) → B(H₂)` a `π₁, π₂`-covariant channel. Then there are a
finite-dimensional unitary representation `π̃ : G → U(K)` and an operator `V : H₂ → H₁ ⊗ K` with
`V π₂(U) = (π₁(U) ⊗ π̃(U)) V` for all `U ∈ G` and `T(A) = V* (A ⊗ 1) V` for all `A`. -/
theorem theorem_3_2_2 {G : Type*} [Group G] {n1 n2 : Type} [Fintype n1] [DecidableEq n1]
    [Fintype n2] [DecidableEq n2]
    (π1 : G →* Matrix.unitaryGroup n1 ℂ) (π2 : G →* Matrix.unitaryGroup n2 ℂ)
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) (hT : KeylQIT.Channels.IsChannel T) (hcov : IsCovariant π1 π2 T) :
    ∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (πt : G →* Matrix.unitaryGroup k ℂ)
      (V : Matrix (n1 × k) n2 ℂ),
      (∀ U : G, V * (π2 U : Matrix n2 n2 ℂ) =
        ((π1 U : Matrix n1 n1 ℂ) ⊗ₖ (πt U : Matrix k k ℂ)) * V) ∧
      KeylQIT.Channels.IsStinespringDilation T V := by sorry

end KeylQIT.Covariant

