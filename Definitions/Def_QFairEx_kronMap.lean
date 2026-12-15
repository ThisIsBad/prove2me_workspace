import Mathlib

namespace QFairEx

open Matrix

/-- **Tensor product of two maps on matrices**, `Φ ⊗ Ψ`.
Chung, Lee, Raizes, Thyagarajan, *Quantum Fair Exchange*, STOC 2027 submission (manuscript of
2026-11-02, sha256 0099b883…), §3.1, p.13: "Operations on specified registers act as the
identity on all other registers, including any reference register entangled with the input."

`kronMap Φ Ψ X = ∑_{i,j,i',j'} X_{(i,i'),(j,j')} · Φ(|i⟩⟨j|) ⊗ Ψ(|i'⟩⟨j'|)`, the linear
extension of `A ⊗ B ↦ Φ A ⊗ Ψ B`. With `Ψ = id` this is `Φ ⊗ id`, an operation on the first
register only.

**Formalization Note.** Defined through matrix units, so it is the tensor product of the linear
maps whenever `Φ`, `Ψ` are linear (as every map of Kraus form is). -/
noncomputable def kronMap {Q R Q' R' : Type} [Fintype Q] [Fintype Q'] [DecidableEq Q]
    [DecidableEq Q'] (Φ : Matrix Q Q ℂ → Matrix R R ℂ) (Ψ : Matrix Q' Q' ℂ → Matrix R' R' ℂ)
    (X : Matrix (Q × Q') (Q × Q') ℂ) : Matrix (R × R') (R × R') ℂ :=
  ∑ i : Q, ∑ j : Q, ∑ i' : Q', ∑ j' : Q',
    X (i, i') (j, j') • Matrix.kroneckerMap (· * ·) (Φ (Matrix.single i j 1)) (Ψ (Matrix.single i' j' 1))

/-- **Partial trace over the second register**: `(Tr₂ X)_{i j} = ∑_e X_{(i,e),(j,e)}`. -/
def ptraceRight {Q E : Type} [Fintype E] (X : Matrix (Q × E) (Q × E) ℂ) : Matrix Q Q ℂ :=
  fun i j => ∑ e, X (i, e) (j, e)

/-- **Partial trace over the first register**: `(Tr₁ X)_{i j} = ∑_e X_{(e,i),(e,j)}`. -/
def ptraceLeft {E Q : Type} [Fintype E] (X : Matrix (E × Q) (E × Q) ℂ) : Matrix Q Q ℂ :=
  fun i j => ∑ e, X (e, i) (e, j)

end QFairEx
