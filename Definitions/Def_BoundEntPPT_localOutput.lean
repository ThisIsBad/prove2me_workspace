import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Information100_P04
open scoped Matrix ComplexOrder

namespace BoundEntPPT

/-- M. Horodecki, P. Horodecki, R. Horodecki, *Mixed-state entanglement and distillation: is there
a "bound" entanglement in nature?*, arXiv:quant-ph/9801069v1, p.2, Eqs. (4)–(5): the unnormalized
output
`ϱ_{2q} = Σ_i A_i ⊗ B_i ϱ^{⊗N} A_i† ⊗ B_i†`
of an operation on `N` copies of `ϱ`, where `A_i` maps Alice's `H_A^{⊗N}` and `B_i` maps Bob's
`H_B^{⊗N}` into the output spaces (`C²` in Eq. (4); "an arbitrary two-component system (not
necessarily 2 × 2 one)" in the generalization of p.2, last paragraph).

**Formalization Note.** `ϱ^{⊗N}` is the published grouped tensor power
`Information100.P04.copies ρ N` on `(Fin N → I) × (Fin N → J)`: Alice's `N` factors first, so that
`A i ⊗ₖ B i` is a local operator. `A i : Matrix K (Fin N → I) ℂ` has the output as its row index.
The family is finite (`Fin m`), as the sum `Σ_i` is; no completeness constraint
`Σ A_i†A_i ⊗ B_i†B_i ≤ 1` is imposed, since the paper states none. The factor `1/M` of Eq. (4) is
omitted, as p.2 prescribes ("For convenience, we will use unnormalized states"); its trace `M` is
the success probability. `ᴴ` is the conjugate transpose (†). At `m = 0` the output is `0`. -/
noncomputable def localOutput {I J K L : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (ρ : Matrix (I × J) (I × J) ℂ) (N : ℕ) {m : ℕ}
    (A : Fin m → Matrix K (Fin N → I) ℂ) (B : Fin m → Matrix L (Fin N → J) ℂ) :
    Matrix (K × L) (K × L) ℂ :=
  ∑ i, Matrix.kronecker (A i) (B i) *
    QAlgorithms.Papers.Independent.Information100.P04.copies ρ N *
    (Matrix.kronecker (A i) (B i))ᴴ

end BoundEntPPT
