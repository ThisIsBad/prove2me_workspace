import Mathlib
import Definitions.Def_UnifLattice_FastVf_Notation
import Definitions.Def_UnifLattice_FastVf_VectorCommitment
import Definitions.Def_UnifLattice_FastVf_ROBP
import Definitions.Def_UnifLattice_FastVf_ProofMatrices

open Matrix

namespace UnifLattice.FastVf

/-- Eq. (3.11), p. 25 (proof of Theorem 3.13): for every reading order `π` of `[3ℓ]` satisfying the
Ordering clause of Definition 3.11 and all `(i, j, k) ∈ [L]³` with associated bit string `z`,
`vec(V_i) ⊗ vec(V_j) ⊗ vec(Ŵ_k) = F_{1, z_{π(1)}} F_{2, z_{π(2)}} ⋯ F_{3ℓ, z_{π(3ℓ)}} r`. -/
theorem eq_3_11 (m : ℕ) (pp : CommitParams m) (ℓ : ℕ) (π : Equiv.Perm (Fin (3 * ℓ)))
    (hπ : IsOrderedPerm ℓ π) (i j k : Fin (2 ^ ℓ)) :
    kron (kron (vec (blockV pp ℓ i)) (vec (blockV pp ℓ j))) (vec (basisCom pp ℓ k)) =
      (List.ofFn fun τ => F pp ℓ π τ (assocString ℓ i j k (π τ))).prod *ᵥ r pp := by sorry

end UnifLattice.FastVf

