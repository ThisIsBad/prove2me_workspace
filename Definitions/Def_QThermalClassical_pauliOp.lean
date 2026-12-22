import Mathlib
import Definitions.Def_QAlgorithms_Defs_Gates

set_option autoImplicit false

namespace QThermalClassical

/-- Operators on a finite register of qubits `Q`, as matrices indexed by computational-basis
strings `Q → Bool` (`false` is `|0⟩`).

Source: J. Cotler, H. Putterman, A. Zlokapa, *When quantum thermal states look classical*,
arXiv:2607.28536 (held version, sha256 7491d0b2…), §2.1, p.11.

**Formalization Note.** The qubits are any finite type `Q` (the paper's `[n]` is `Fin n`);
the Hilbert space `(ℂ²)^{⊗n}` is `(Q → Bool) → ℂ`. -/
abbrev Op (Q : Type) := Matrix (Q → Bool) (Q → Bool) ℂ

/-- A Pauli word on `Q`: at each qubit one of `0, 1, 2, 3`, standing for `I, X, Y, Z`
(arXiv:2607.28536, §2.1, p.11, "Pauli string"). -/
abbrev PauliWord (Q : Type) := Q → Fin 4

/-- The single-qubit Pauli matrix with index `0, 1, 2, 3 ↦ I, X, Y, Z`, using the published
matrices `QAlgorithms.pauliX/Y/Z`. -/
def pauli1 (a : Fin 4) : Matrix Bool Bool ℂ :=
  if a = 0 then 1 else if a = 1 then QAlgorithms.pauliX
  else if a = 2 then QAlgorithms.pauliY else QAlgorithms.pauliZ

/-- The tensor product `⊗_q M_q` of single-qubit operators, entrywise in the computational
basis: `(⊗_q M_q)_{a,b} = ∏_q (M_q)_{a_q, b_q}`. -/
def tensorOp {Q : Type} [Fintype Q] (M : Q → Matrix Bool Bool ℂ) : Op Q :=
  Matrix.of fun a b => ∏ q, M q (a q) (b q)

/-- The support `supp(P) ⊆ Q` of a Pauli word: the qubits on which it acts nontrivially
(arXiv:2607.28536, §2.1, p.11). -/
def pauliSupport {Q : Type} [Fintype Q] (P : PauliWord Q) : Finset Q :=
  Finset.univ.filter fun q => P q ≠ 0

/-- The Pauli string `P = ⊗_q σ_{P(q)}` of a Pauli word, as an operator on `Q`
(arXiv:2607.28536, §2.1, p.11). -/
def pauliOp {Q : Type} [Fintype Q] (P : PauliWord Q) : Op Q :=
  tensorOp fun q => pauli1 (P q)

end QThermalClassical
