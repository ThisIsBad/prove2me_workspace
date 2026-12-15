import Mathlib
import Definitions.Def_BoundInfo_QuantumStates

set_option autoImplicit false

open Classical Matrix Kronecker

namespace BoundInfo

/-- Eqs. (J.6)-(J.7), arXiv:2607.25838v2, pp. 21-22: for `2 ≤ α ≤ 4`, every outcome `z` and every
enumeration `n_z : S_z ≃ {0, …, r_z − 1}` of `S_z = {k : q_α(z | k) > 0}`, the vectors
`|η_{z,ℓ}⟩` of (J.5) satisfy `∑_{ℓ < r_z} |η_{z,ℓ}⟩⟨η_{z,ℓ}| = E_z`, and
`P(x, y, z, ℓ) = Tr[(A_x ⊗ B_y ⊗ |η_{z,ℓ}⟩⟨η_{z,ℓ}|)|Ψ_α⟩⟨Ψ_α|] = P(x, y, z)/r_z`, so given `z` the
index `ℓ` is uniform and independent of `(X, Y)`. -/
theorem eq_J_6_J_7 (α : ℝ) (h₂ : 2 ≤ α) (h₄ : α ≤ 4) (z : Option (Fin 2)) {r : ℕ}
    (nz : {k : Fin 7 // 0 < adaptedProb α z k} ≃ Fin r) :
    (∑ ℓ : Fin r, vecMulVec (refinementVec α z nz ℓ) (star (refinementVec α z nz ℓ)) =
      eveEffect α z) ∧
    ∀ (x y : Fin 2) (ℓ : Fin r),
      (star (purification α) ⬝ᵥ (((aliceEffect x ⊗ₖ bobEffect y) ⊗ₖ
          vecMulVec (refinementVec α z nz ℓ) (star (refinementVec α z nz ℓ))) *ᵥ
          purification α)).re =
        adaptedLaw α (x, y, z) / r := by sorry

end BoundInfo

