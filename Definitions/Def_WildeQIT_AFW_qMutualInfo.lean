import Mathlib
import Definitions.Def_QAlgorithms_Defs_Ensemble
import Definitions.Def_WildeQIT_partialTrace

namespace WildeQIT.AFW

/-- Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Definition 11.6.1, (11.67), p. 334:
"The quantum mutual information of a bipartite state ρ_AB ∈ D(H_A ⊗ H_B) is defined as follows:
I(A; B)_ρ ≡ H(A)_ρ + H(B)_ρ − H(AB)_ρ."

**Formalization Note.** The bipartite system is the index type `A × B` (Kronecker convention);
`ρ_A = Tr_B ρ` is `WildeQIT.partialTraceRight ρ`, `ρ_B = Tr_A ρ` is `WildeQIT.partialTraceLeft ρ`,
and `H` is the published von Neumann entropy `QAlgorithms.vnEntropy` (base-2 logarithm,
`H(ρ) = −Tr ρ log₂ ρ`). The definition is total on matrices; statements assume density
operators. -/
noncomputable def qMutualInfo {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  QAlgorithms.vnEntropy (WildeQIT.partialTraceRight ρ) +
    QAlgorithms.vnEntropy (WildeQIT.partialTraceLeft ρ) - QAlgorithms.vnEntropy ρ

end WildeQIT.AFW
