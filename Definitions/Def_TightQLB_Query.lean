import Mathlib
import Definitions.Def_QAlgorithms_Defs_Query
open QAlgorithms

namespace TightQLB

/-!
# Registers, the value oracle and the controlled query

Bhateja, Esmaili, Mantri, *Tight Query Lower Bounds for Quantum Sampling, with an Application to
Certified Randomness*, arXiv:2610.06721 (version of sha256 00a999f1…), §3.1, Eq. (8), p.13
(PDF p.16); §3.2, Lemma 3.2, Eq. (14), p.16 (PDF p.19); §4, p.21 (PDF p.24).

The value oracle is `O_f|x, b⟩ = |x, b ⊕ (1 − f(x))/2⟩` on an address register `X` of `n` qubits and a
target qubit `T` (8). For an oracle unitary `O_ω` on a query register `Q`, the controlled query is
`O^c_ω = |0⟩⟨0|_C ⊗ I + |1⟩⟨1|_C ⊗ O_ω` on a control qubit `C` and `Q` (14).

**Formalization Note.**
* The query register is an arbitrary finite type `Q`, and the oracle is its matrix `O : Matrix Q Q ℂ`,
  so the experiment and its normal form are stated for every oracle, as in Definition 3.1 and
  Lemma 3.2 (which cover both of the paper's ensembles). The Fourier ensemble has `Q = X × T =
  Qubits n × Bool` and `O = valueOracle fb`.
* The device register is `Reg Q W = (C × Q) × W` with `C = Bool` and a finite workspace `W`.
* With `f(x) = (−1)^{fb x}`, `(1 − f(x))/2 = [fb x]`, so `O_f` is the published
  `QAlgorithms.xorOracle fb`, the permutation matrix of `(x, b) ↦ (x, b ⊕ fb x)`.
-/

/-- The device register: a control qubit `C`, the query register `Q`, and a finite workspace `W`. -/
abbrev Reg (Q W : Type) := (Bool × Q) × W

/-- Eq. (14), p.16 (PDF p.19): the controlled query `O^c = |0⟩⟨0|_C ⊗ I + |1⟩⟨1|_C ⊗ O` on `C × Q`. -/
def ctrl {Q : Type} [DecidableEq Q] (O : Matrix Q Q ℂ) : Matrix (Bool × Q) (Bool × Q) ℂ :=
  Matrix.of fun p p' => if p.1 = p'.1 then (if p.1 then O p.2 p'.2 else
    (if p.2 = p'.2 then 1 else 0)) else 0

/-- Lemma 3.2, p.16 (PDF p.19): the controlled query acting on `C × Q` and trivially on the
workspace `W`. -/
noncomputable def queryOn {Q : Type} [DecidableEq Q] (O : Matrix Q Q ℂ) (W : Type)
    [DecidableEq W] : Matrix (Reg Q W) (Reg Q W) ℂ :=
  Matrix.kronecker (ctrl O) (1 : Matrix W W ℂ)

/-- Eq. (8), p.13 (PDF p.16): the value oracle `O_f |x, b⟩ = |x, b ⊕ (1 − f(x))/2⟩ = |x, b ⊕ fb x⟩`
on the address register `X` and the target qubit `T`, for `f = (−1)^{fb}`. -/
def valueOracle {n : ℕ} (fb : Qubits n → Bool) : Matrix (Qubits n × Bool) (Qubits n × Bool) ℂ :=
  xorOracle fb

end TightQLB
