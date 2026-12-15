import Mathlib
import Definitions.Def_PTCommutant_OperatorBasis_Model

namespace PTCommutant.OperatorBasis
open QAlgorithms.Schur

theorem eq_21 {m d : ℕ} (F : IrrepFamily m) (B : SchurBasis F d)
    (π : Fin (m + 1) → Equiv.Perm (Fin (m + 1))) (hπ : ∀ k, π k (Fin.last m) = k)
    (a b : Fin (m + 1)) (α : F.ι) (i j : Fin (F.dim α)) :
    EOp B α i j ∈ groupAlg d m ∧
      vOp B π a b α i j =
        tensorPermutation d (m + 2) (liftPerm (m + 1) 1 (π a)) * embedOp (EOp B α i j) *
          ptLast (tensorPermutation d (m + 2) (swapLast m)) *
          tensorPermutation d (m + 2) ((liftPerm (m + 1) 1 (π b))⁻¹) ∧
      vOp B π a b α i j ∈ algM d m := by sorry

end PTCommutant.OperatorBasis

