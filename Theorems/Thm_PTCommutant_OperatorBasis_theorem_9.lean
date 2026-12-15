import Mathlib
import Definitions.Def_PTCommutant_OperatorBasis_Model

namespace PTCommutant.OperatorBasis
open QAlgorithms.Schur

theorem theorem_9 {m d : ℕ} (F : IrrepFamily m) (B : SchurBasis F d)
    (π : Fin (m + 1) → Equiv.Perm (Fin (m + 1))) (hπ : ∀ k, π k (Fin.last m) = k) :
    (∀ (a b : Fin (m + 1)) (α : F.ι) (i j : Fin (F.dim α)),
      vOp B π a b α i j =
        ((F.dim α : ℂ) / (m.factorial : ℂ)) •
          ∑ σ : Equiv.Perm (Fin m), ((F.rep α σ i j : ℝ) : ℂ) •
            ptLast (tensorPermutation d (m + 2) (fPerm π b a σ))) ∧
    (∀ (a b : Fin (m + 1)) (α : F.ι) (i j : Fin (F.dim α)), vOp B π a b α i j ∈ algA d m) ∧
    (∀ (a b : Fin (m + 1)) (σ : Equiv.Perm (Fin m)),
      ptLast (tensorPermutation d (m + 2) (fPerm π a b σ)) =
        ∑ α : F.ι, ∑ i : Fin (F.dim α), ∑ j : Fin (F.dim α),
          ((F.rep α σ i j : ℝ) : ℂ) • vOp B π b a α i j) := by sorry

end PTCommutant.OperatorBasis

