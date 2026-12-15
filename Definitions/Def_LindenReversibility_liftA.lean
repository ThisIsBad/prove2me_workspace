import Mathlib

namespace LindenReversibility

/-- Linden, Popescu, Schumacher, Westmoreland, arXiv:quant-ph/9912039v1, p.2 (eq. (7): the
operator `P_k ⊗ I ⊗ I`) and p.3 (eq. (14)): an operator `K` on Alice's (the first factor `A`) local system,
acting on the joint system as `K ⊗ 1_B ⊗ 1_C`.

**Formalization Note.** The joint index type is `A × (B × C)`: Alice is the first factor and
Bob-Claire the second (so `QAlgorithms.traceLeft` traces out Alice and
`QAlgorithms.traceRight` traces out Bob-Claire). `Matrix.kronecker X Y (i₁, i₂) (j₁, j₂) =
X i₁ j₁ * Y i₂ j₂`. -/
def liftA {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (K : Matrix A A ℂ) :
    Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  Matrix.kronecker K (1 : Matrix (B × C) (B × C) ℂ)

end LindenReversibility
