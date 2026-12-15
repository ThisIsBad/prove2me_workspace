import Definitions.Def_LindbladTolerant_Testing_matrix_model

set_option autoImplicit false
open scoped ComplexOrder
noncomputable section
open scoped BigOperators ComplexConjugate Matrix

namespace LindbladTolerant.Testing

abbrev Qubits (n : ℕ) := Fin n → Bool
abbrev Pauli (n : ℕ) := Fin n → Fin 4

def onePauli (p : Fin 4) : Op Bool := fun x y =>
  if p = 0 then if x = y then 1 else 0
  else if p = 1 then if x ≠ y then 1 else 0
  else if p = 2 then if x = false ∧ y = true then -Complex.I
    else if x = true ∧ y = false then Complex.I else 0
  else if x = y then if x = false then 1 else -1 else 0

def pauliMatrix {n : ℕ} (p : Pauli n) : Op (Qubits n) :=
  fun x y => ∏ i, onePauli (p i) (x i) (y i)

def support {n : ℕ} (p : Pauli n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => p i ≠ 0)
def weight {n : ℕ} (p : Pauli n) : ℕ := (support p).card

def pauliCoefficient {n : ℕ} (l : Op (Qubits n)) (p : Pauli n) : ℂ :=
  (pauliMatrix p * l).trace / (2^n : ℂ)

def IsLocalJump {n : ℕ} (k : ℕ) (l : Op (Qubits n)) : Prop :=
  ∃ s : Finset (Fin n), s.card ≤ k ∧
    ∀ p : Pauli n, ¬ support p ⊆ s → pauliCoefficient l p = 0

/-- A representation is finite, traceless, and may have no jumps. It imposes no
locality, Hamiltonian strength, degree or overlap assumption. -/
structure LindbladRepresentation (n : ℕ) where
  hamiltonian : Op (Qubits n)
  hermitian : hamiltonian.IsHermitian
  count : ℕ
  jump : Fin count → Op (Qubits n)
  traceless : ∀ a, (jump a).trace = 0

variable {n : ℕ}

def hamiltonianGenerator (h : Op (Qubits n)) : Super (Qubits n) (Qubits n) :=
  (-Complex.I) • (leftRight h 1 - leftRight 1 h)

def representationA (r : LindbladRepresentation n) : Op (Qubits n) :=
  ∑ a, (r.jump a).conjTranspose * r.jump a

def representationC (r : LindbladRepresentation n) : Op (Qubits n × Qubits n) :=
  ∑ a, outer (ket (r.jump a)) (ket (r.jump a))

def representationD (r : LindbladRepresentation n) : Super (Qubits n) (Qubits n) :=
  (∑ a, conjugation (r.jump a)) -
    (1/2 : ℂ) • (leftRight (representationA r) 1 + leftRight 1 (representationA r))

def generator (r : LindbladRepresentation n) : Super (Qubits n) (Qubits n) :=
  hamiltonianGenerator r.hamiltonian + representationD r

def IsLindblad (g : Super (Qubits n) (Qubits n)) : Prop :=
  ∃ r : LindbladRepresentation n, generator r = g

/-- Canonical data are computed from the projected Choi block. Lemma 2.3 must
prove agreement with representation data; no such identity is an axiom. -/
def canonicalC (g : Super (Qubits n) (Qubits n)) : Op (Qubits n × Qubits n) :=
  orthogonalProjector * choi g * orthogonalProjector

def canonicalA (g : Super (Qubits n) (Qubits n)) : Op (Qubits n) :=
  (2^n : ℂ) • (traceSystem (canonicalC g)).transpose

def canonicalD (g : Super (Qubits n) (Qubits n)) : Super (Qubits n) (Qubits n) :=
  inverseChoi (canonicalC g) -
    (1/2 : ℂ) • (leftRight (canonicalA g) 1 + leftRight 1 (canonicalA g))

def rate (g : Super (Qubits n) (Qubits n)) : ℝ := (canonicalC g).trace.re

/-- No jump state is defined at zero rate: every use carries the positive-rate domain. -/
def jumpState (g : Super (Qubits n) (Qubits n)) (_positive : 0 < rate g) :
    Op (Qubits n × Qubits n) := ((rate g : ℂ)⁻¹) • canonicalC g

def functional (sigma : Op (Qubits n × Qubits n)) : ℝ :=
  (sigma * sigma).trace.re + ((2^n : ℝ) *
    (traceSystem sigma * traceSystem sigma).trace.re - 1) / 2

/-- Existential locality of a representation, rather than locality of every representation. -/
def LocalGenerator (k : ℕ) (g : Super (Qubits n) (Qubits n)) : Prop :=
  ∃ r : LindbladRepresentation n, generator r = g ∧ ∀ a, IsLocalJump k (r.jump a)

def SourceClass (k : ℕ) (bound : ℝ) (g : Super (Qubits n) (Qubits n)) : Prop :=
  LocalGenerator k g ∧ diamond g ≤ bound

end LindbladTolerant.Testing
