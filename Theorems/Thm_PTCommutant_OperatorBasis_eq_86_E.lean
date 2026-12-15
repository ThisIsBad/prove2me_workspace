import Mathlib
import Definitions.Def_PTCommutant_OperatorBasis_Model

namespace PTCommutant.OperatorBasis
open QAlgorithms.Schur

theorem eq_86_E {m d : ℕ} (F : IrrepFamily m) (B : SchurBasis F d) (α : F.ι)
    (i j : Fin (F.dim α)) :
    EOp B α i j =
      ((F.dim α : ℂ) / (m.factorial : ℂ)) •
        ∑ σ : Equiv.Perm (Fin m), ((F.rep α σ i j : ℝ) : ℂ) • tensorPermutation d m σ := by sorry

end PTCommutant.OperatorBasis

