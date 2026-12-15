import Mathlib
import Definitions.Def_PTCommutant_OperatorBasis_Model

namespace PTCommutant.OperatorBasis

theorem eq_139 {m : ℕ} (F : IrrepFamily m) :
    (∀ (α : F.ι) (i j k p : Fin (F.dim α)),
      (1 / (m.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin m), F.rep α σ i j * F.rep α (σ⁻¹) k p =
        if i = p ∧ j = k then 1 / (F.dim α : ℝ) else 0) ∧
    (∀ (α β : F.ι), α ≠ β → ∀ (i j : Fin (F.dim α)) (k p : Fin (F.dim β)),
      ∑ σ : Equiv.Perm (Fin m), F.rep α σ i j * F.rep β (σ⁻¹) k p = 0) := by sorry

end PTCommutant.OperatorBasis

