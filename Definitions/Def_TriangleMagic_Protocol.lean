import Mathlib
import Definitions.Def_TriangleMagic_Basic

set_option autoImplicit false

/-!
# Stabilizer protocols with post-selection, and single-qubit magic conversion

arXiv:2512.16777v2, Theorem 2, p. 3 ("Clifford unitary rotations, Pauli measurements with
post-selection, and stabilizer ancillas"); Theorem 3, p. 3; Theorem 4, p. 4.

A protocol acts on unnormalized positive operators on a varying number of qubits, a pair
`⟨m, ρ⟩ : Σ m, Mat m`. One step is one of: appending a stabilizer ancilla `σ ∈ STAB_k`
(`ρ ↦ ρ ⊗ σ`); conjugating by a Clifford unitary on all current qubits; measuring a Hermitian
Pauli operator `P` and post-selecting the outcome `±1` (`ρ ↦ Π ρ Π`, `Π = (I ± P)/2`); discarding
the last `k` qubits (partial trace). A protocol is any finite sequence of steps. Following a
post-selected branch fixes every measurement outcome, so no classical feed-forward is needed;
the branch has nonzero probability iff the final operator is nonzero.
-/

namespace TriangleMagic

open QThermalClassical QThermalClassical.Supplement

/-- The projector `(I + sP)/2` on the outcome `s = ±1` (`true ↦ +1`, `false ↦ −1`) of the
Pauli measurement `P`. -/
noncomputable def pauliProjector {m : ℕ} (P : Mat m) (s : Bool) : Mat m :=
  (1 / 2 : ℂ) • (1 + (if s then (1 : ℂ) else -1) • P)

/-- One step of a stabilizer protocol with post-selection, on `Σ m, Mat m`. -/
inductive StabStep : (Σ m, Mat m) → (Σ m, Mat m) → Prop
  /-- Append a `k`-qubit stabilizer ancilla `σ ∈ STAB_k` after the current qubits. -/
  | ancilla {m k : ℕ} (ρ : Mat m) (σ : Mat k) (hσ : σ ∈ (STAB : Set (Mat k))) :
      StabStep ⟨m, ρ⟩ ⟨m + k, tensorQ ρ σ⟩
  /-- Conjugate by a Clifford unitary `U`: `ρ ↦ U ρ U†`. -/
  | clifford {m : ℕ} (ρ : Mat m) (U : Mat m) (hU : IsClifford U) :
      StabStep ⟨m, ρ⟩ ⟨m, U * ρ * star U⟩
  /-- Measure a Hermitian Pauli operator `P` and post-select the outcome `s`:
  `ρ ↦ Π ρ Π`, `Π = (I ± P)/2`. -/
  | measure {m : ℕ} (ρ : Mat m) (P : Mat m) (hP : P ∈ pauliGroup (Fin m))
      (hH : P.IsHermitian) (s : Bool) :
      StabStep ⟨m, ρ⟩ ⟨m, pauliProjector P s * ρ * pauliProjector P s⟩
  /-- Discard (trace out) the last `k` qubits. -/
  | discard {m k : ℕ} (ρ : Mat (m + k)) : StabStep ⟨m + k, ρ⟩ ⟨m, ptraceRight ρ⟩

/-- `a` is turned into `b` by a finite sequence of protocol steps. -/
def StabReach : (Σ m, Mat m) → (Σ m, Mat m) → Prop :=
  Relation.ReflTransGen StabStep

/-- A post-selected single-qubit output that is magic: nonzero (the branch has nonzero
probability) and its normalization `τ / Tr τ` lies outside `STAB_1`. -/
def IsMagicOutput (τ : Mat 1) : Prop :=
  τ ≠ 0 ∧ (τ.trace)⁻¹ • τ ∉ (STAB : Set (Mat 1))

/-- `ρ` can be non-deterministically transformed into a single-qubit magic state by Clifford
unitaries, Pauli measurements with post-selection and stabilizer ancillas (Theorem 2, p. 3). -/
def Convertible {n : ℕ} (ρ : Mat n) : Prop :=
  ∃ τ : Mat 1, StabReach ⟨n, ρ⟩ ⟨1, τ⟩ ∧ IsMagicOutput τ

/-- `N` copies `ρ^{⊗N}` of an `m`-qubit operator, on `m N` qubits (copy `t` on the qubits
`m t, …, m t + m − 1`); `ρ^{⊗0}` is the `1 × 1` identity on `0` qubits. -/
noncomputable def tensorPowSigma {m : ℕ} (ρ : Mat m) : ℕ → Σ k, Mat k
  | 0 => ⟨0, 1⟩
  | N + 1 => ⟨(tensorPowSigma ρ N).1 + m, tensorQ (tensorPowSigma ρ N).2 ρ⟩

end TriangleMagic
