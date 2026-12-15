import Mathlib
import Definitions.Def_QAlgorithms_Defs_BipartiteSeparability
open scoped Matrix ComplexOrder

namespace BoundEntPPT

/-- M. Horodecki, P. Horodecki, R. Horodecki, *Mixed-state entanglement and distillation: is there
a "bound" entanglement in nature?*, arXiv:quant-ph/9801069v1, p.2, Eqs. (7)–(9): "Note that the operators A_{i₀} and B_{i₀} act into
two-dimensional space C², hence they can be written in the form A_{i₀} = |0⟩⟨ψ_A| + |1⟩⟨φ_A|,
B_{i₀} = |0⟩⟨ψ_B| + |1⟩⟨φ_B|, (7) … Let us now consider two-dimensional projectors P_A and P_B
which project onto the spaces spanned by ψ_A, φ_A and ψ_B, φ_B respectively. Then we have
ϱ_{i₀} = A_{i₀} ⊗ B_{i₀} (P_A ⊗ P_B ϱ^{⊗N} P_A ⊗ P_B) A_{i₀}† ⊗ B_{i₀}†. (8) Now, since a product
action cannot convert separable state into inseparable one, we obtain that also the state
ϱ′ = P_A ⊗ P_B ϱ^{⊗N} P_A ⊗ P_B (9) is inseparable."

Let `X ⪰ 0` on `I × J` (the paper's `ϱ^{⊗N}`) and `A : I → C²`, `B : J → C²` with
`(A ⊗ B) X (A ⊗ B)†` not separable. Then there are two-dimensional orthogonal projectors `P_A`,
`P_B` (Hermitian, idempotent, rank 2) onto subspaces containing the vectors `ψ_A, φ_A`
(resp. `ψ_B, φ_B`) of (7), i.e. `A P_A = A`, `B P_B = B`, such that Eq. (8) holds and the
compression `ϱ′ = (P_A ⊗ P_B) X (P_A ⊗ P_B)` of Eq. (9) is not separable.

**Formalization Note.** `A P_A = A` with `P_A` Hermitian says that `P_A` fixes the columns of
`A†`, which are `ψ_A, φ_A`; with rank exactly 2 this makes `P_A` the projector onto
`span{ψ_A, φ_A}` of the text. The hypothesis `X ⪰ 0` is the paper's (`X = ϱ^{⊗N}`): it is what
forces `ψ_A, φ_A` (and `ψ_B, φ_B`) to be linearly independent, since a rank-one `A` gives a
product, hence separable, output. Separability is the published cone
`Entanglement.IsSeparablePositive`; `ᴴ` is the conjugate transpose. -/
theorem compression_inseparable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (X : Matrix (I × J) (I × J) ℂ) (hX : X.PosSemidef)
    (A : Matrix (Fin 2) I ℂ) (B : Matrix (Fin 2) J ℂ)
    (h : ¬ QAlgorithms.Entanglement.IsSeparablePositive
      (Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ)) :
    ∃ PA : Matrix I I ℂ, ∃ PB : Matrix J J ℂ,
      (PA.IsHermitian ∧ PA * PA = PA ∧ PA.rank = 2) ∧
      (PB.IsHermitian ∧ PB * PB = PB ∧ PB.rank = 2) ∧
      A * PA = A ∧ B * PB = B ∧
      Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ =
        Matrix.kronecker A B * (Matrix.kronecker PA PB * X * Matrix.kronecker PA PB) *
          (Matrix.kronecker A B)ᴴ ∧
      ¬ QAlgorithms.Entanglement.IsSeparablePositive
        (Matrix.kronecker PA PB * X * Matrix.kronecker PA PB) := by sorry

end BoundEntPPT

