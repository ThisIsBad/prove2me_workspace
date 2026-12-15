import Mathlib
import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_QAlgorithms_Defs_BipartiteSeparability
import Definitions.Def_QAlgorithms_Papers_Independent_Information100_P04
import Definitions.Def_BoundEntPPT_IsDistillable
open scoped Matrix ComplexOrder

namespace BoundEntPPT

/-- M. Horodecki, P. Horodecki, R. Horodecki, *Mixed-state entanglement and distillation: is there
a "bound" entanglement in nature?*, arXiv:quant-ph/9801069v1, p.3 (unnumbered, necessity half of the characterization): "Indeed, as shown above,
if a state ϱ is distillable then there exist two-dimensional projections P_A and P_B so that the
state ϱ′ given by eq. (9) is inseparable."

For a distillable state `ρ` there are `N` and two-dimensional orthogonal projectors `P_A` on
`H_A^{⊗N}` and `P_B` on `H_B^{⊗N}` such that `ϱ′ = (P_A ⊗ P_B) ϱ^{⊗N} (P_A ⊗ P_B)` is not
separable.

**Formalization Note.** A state is a published `IsDensityMatrix` (PSD, trace 1; p.4,
footnote [8]). `ϱ^{⊗N}` is `Information100.P04.copies ρ N` (Alice's factors first). A
"two-dimensional projection" is Hermitian, idempotent and of rank exactly 2. Separability is the
published cone `Entanglement.IsSeparablePositive`. Reading of "distillable": `IsDistillable`. -/
theorem distillable_exists_inseparable_compression {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (ρ : Matrix (I × J) (I × J) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hD : IsDistillable ρ) :
    ∃ N : ℕ, ∃ PA : Matrix (Fin N → I) (Fin N → I) ℂ, ∃ PB : Matrix (Fin N → J) (Fin N → J) ℂ,
      (PA.IsHermitian ∧ PA * PA = PA ∧ PA.rank = 2) ∧
      (PB.IsHermitian ∧ PB * PB = PB ∧ PB.rank = 2) ∧
      ¬ QAlgorithms.Entanglement.IsSeparablePositive
        (Matrix.kronecker PA PB *
          QAlgorithms.Papers.Independent.Information100.P04.copies ρ N *
          Matrix.kronecker PA PB) := by sorry

end BoundEntPPT

