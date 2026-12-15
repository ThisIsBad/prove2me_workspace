import Mathlib

namespace LindenReversibility

/-- Linden, Popescu, Schumacher, Westmoreland, arXiv:quant-ph/9912039v1, p.2 (eq. (7): the
operator `P_k ⊗ I ⊗ I`) and p.3 (eq. (14)): an operator `K` on Claire's (the factor `C`) local system,
acting on the joint system as `1_A ⊗ 1_B ⊗ K`.

**Formalization Note.** The joint index type is `A × (B × C)`: Alice is the first factor and
Bob-Claire the second (so `QAlgorithms.traceLeft` traces out Alice and
`QAlgorithms.traceRight` traces out Bob-Claire). `Matrix.kronecker X Y (i₁, i₂) (j₁, j₂) =
X i₁ j₁ * Y i₂ j₂`. -/
def liftC {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (K : Matrix C C ℂ) :
    Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  Matrix.kronecker (1 : Matrix A A ℂ) (Matrix.kronecker (1 : Matrix B B ℂ) K)

end LindenReversibility
