import Mathlib

namespace LindenReversibility

/-- Linden, Popescu, Schumacher, Westmoreland, arXiv:quant-ph/9912039v1, p.2 (eq. (7): the
operator `P_k ⊗ I ⊗ I`) and p.3 (eq. (14)): an operator `K` on Bob's (the factor `B`) local system,
acting on the joint system as `1_A ⊗ K ⊗ 1_C`.

**Formalization Note.** The joint index type is `A × (B × C)`: Alice is the first factor and
Bob-Claire the second (so `QAlgorithms.traceLeft` traces out Alice and
`QAlgorithms.traceRight` traces out Bob-Claire). `Matrix.kronecker X Y (i₁, i₂) (j₁, j₂) =
X i₁ j₁ * Y i₂ j₂`. -/
def liftB {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (K : Matrix B B ℂ) :
    Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  Matrix.kronecker (1 : Matrix A A ℂ) (Matrix.kronecker K (1 : Matrix C C ℂ))

end LindenReversibility
