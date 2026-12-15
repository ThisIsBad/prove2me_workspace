import Mathlib
import Definitions.Def_UnifLattice_FastVf_Notation
import Definitions.Def_UnifLattice_FastVf_VectorCommitment
import Definitions.Def_UnifLattice_FastVf_QuadraticCommitment
import Definitions.Def_UnifLattice_FastVf_ROBP
import Definitions.Def_UnifLattice_FastVf_ProofMatrices

open Matrix
open scoped Kronecker

namespace UnifLattice.FastVf

/-- Eq. (3.14), p. 26 (proof of Theorem 3.13), with `v_g` of Eq. (3.10) for `g` the value of the
ordered branching program `B = (π, {M_{τ,b}}, s, t)`:
`v_g = Σ_{b ∈ {0,1}^{3ℓ}} (sᵀ ⊗ I_{m⁶})(M_{1,b₁} ⊗ F_{1,b₁}) ⋯ (M_{3ℓ,b_{3ℓ}} ⊗ F_{3ℓ,b_{3ℓ}})(t ⊗ r)
     = (sᵀ ⊗ I_{m⁶}) (Σ_{b ∈ {0,1}} M_{1,b} ⊗ F_{1,b}) ⋯ (Σ_{b ∈ {0,1}} M_{3ℓ,b} ⊗ F_{3ℓ,b}) (t ⊗ r)`.
The row index of `sᵀ ⊗ I_{m⁶}` is `Unit × [m⁶]`. -/
theorem eq_3_14 (m : ℕ) (pp : CommitParams m) (B : ROBP) (hB : B.Ordered) :
    (fun q : Unit × K6 m => vg pp B.ℓ B.value q.2) =
        ∑ b : Fin (3 * B.ℓ) → Fin 2,
          ((replicateRow Unit B.sz ⊗ₖ (1 : Matrix (K6 m) (K6 m) ℤ)) *
            (List.ofFn fun τ => B.Mz τ (b τ) ⊗ₖ F pp B.ℓ B.π τ (b τ)).prod) *ᵥ
              kron B.tz (r pp) ∧
      ∑ b : Fin (3 * B.ℓ) → Fin 2,
          ((replicateRow Unit B.sz ⊗ₖ (1 : Matrix (K6 m) (K6 m) ℤ)) *
            (List.ofFn fun τ => B.Mz τ (b τ) ⊗ₖ F pp B.ℓ B.π τ (b τ)).prod) *ᵥ
              kron B.tz (r pp) =
        ((replicateRow Unit B.sz ⊗ₖ (1 : Matrix (K6 m) (K6 m) ℤ)) *
            (List.ofFn fun τ => ∑ b : Fin 2, B.Mz τ b ⊗ₖ F pp B.ℓ B.π τ b).prod) *ᵥ
          kron B.tz (r pp) := by sorry

end UnifLattice.FastVf

