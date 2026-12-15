import Mathlib
import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_QAlgorithms_Papers_Independent_Information100_P04
import Definitions.Def_BoundEntPPT_IsDistillable
open scoped Matrix ComplexOrder

namespace BoundEntPPT

/-- M. Horodecki, P. Horodecki, R. Horodecki, *Mixed-state entanglement and distillation: is there
a "bound" entanglement in nature?*, arXiv:quant-ph/9801069v1, p.3 (unnumbered main result; abstract p.1, proof p.2): "Thus we showed that if a
state ϱ is distillable, it must violate the Peres separability criterion." Abstract: "It is shown
that if a mixed state can be distilled to the singlet form, it must violate partial
transposition criterion [A. Peres, Phys. Rev. Lett. 76, 1413 (1996)]."

Every distillable state `ρ` on a finite-dimensional `H_A ⊗ H_B` has a partial transpose
`ρ^{T_B}` that is not positive semidefinite. Equivalently, states with positive partial
transpose cannot be distilled.

**Formalization Note.** A state is a published `IsDensityMatrix` (PSD, trace 1; p.4,
footnote [8]) on `I × J` for arbitrary finite `I`, `J`. `T_B` is the published
`Information100.P04.gamma` (Eq. (3), second factor, computational product basis; p.2: "its
eigenvalues do not" depend on the basis). "Violates the criterion" (a negative eigenvalue) is
`¬ PosSemidef`, equivalent for the Hermitian `ρ^{T_B}`. Reading of "distillable":
`IsDistillable` — for every `ε > 0` some `N` and one finite family of Eq. (4) operations into
`C² ⊗ C²` give an output of positive trace (success probability) and singlet fidelity at least
`1 − ε`; one pair, the class of Eq. (4) (which contains LOCC) and no completeness constraint
make the hypothesis weaker and the theorem stronger. -/
theorem distillable_partialTranspose_not_posSemidef {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (ρ : Matrix (I × J) (I × J) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hD : IsDistillable ρ) :
    ¬ (QAlgorithms.Papers.Independent.Information100.P04.gamma ρ).PosSemidef := by sorry

end BoundEntPPT

