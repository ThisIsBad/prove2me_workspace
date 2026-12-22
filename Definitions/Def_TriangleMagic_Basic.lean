import Mathlib
import Definitions.Def_QThermalClassical_Supplement_STAB
import Definitions.Def_WildeQIT_partialTrace

set_option autoImplicit false

open scoped Kronecker ComplexOrder

/-!
# n-qubit operators, density matrices, overlaps, tensor products and Clifford unitaries

Z. Liu, T. Haug, Q. Ye, Z.-W. Liu, I. Roth, *Triangle Criterion: a mixed-state magic criterion
with applications in distillation and detection*, arXiv:2512.16777v2, Section II, p. 2.

The `n`-qubit Hilbert space `(ℂ²)^{⊗n}` has computational basis `Fin n → Bool` (`false` is `|0⟩`),
as in the published layer `QThermalClassical.Op`. Pure stabilizer states
(`QThermalClassical.Supplement.IsStabilizerState`), the Pauli group
(`QThermalClassical.Supplement.pauliGroup`, phases `iʲ` included) and the stabilizer polytope
`STAB_n` (`QThermalClassical.Supplement.STAB`, the real convex hull of the projectors `|ψ⟩⟨ψ|`)
are the published definitions; this module adds what the paper uses on top of them.
-/

namespace TriangleMagic

open QThermalClassical QThermalClassical.Supplement

/-- Operators on `n` qubits: `2ⁿ × 2ⁿ` complex matrices indexed by bit strings `Fin n → Bool`. -/
abbrev Mat (n : ℕ) := Op (Fin n)

/-- Vectors of the `n`-qubit Hilbert space `(ℂ²)^{⊗n}`. -/
abbrev Ket (n : ℕ) := (Fin n → Bool) → ℂ

/-- A unit vector: `∑ₓ |ψ(x)|² = 1`. -/
def IsUnitKet {ι : Type} [Fintype ι] (ψ : ι → ℂ) : Prop :=
  ∑ x, ‖ψ x‖ ^ 2 = 1

/-- The rank-one operator `|ψ⟩⟨ψ|` (the paper writes `ψ` for it, p. 2). -/
def proj {ι : Type} (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec ψ (star ψ)

/-- A density matrix: positive semidefinite with trace one. -/
def IsDensity {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The real part of the Hilbert–Schmidt pairing, `Re Tr(A B)`. For Hermitian `A`, `B` the trace
is real, so this is the paper's `Tr(AB)` (e.g. `Tr(ρψ)`, `Tr(ψᵢψⱼ) = |⟨ψᵢ|ψⱼ⟩|²`, `Tr(Wρ)`). -/
def ovl {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) : ℝ :=
  (A * B).trace.re

/-- The purity `Tr ρ² = Re Tr(ρ ρ)`. -/
def purity {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  ovl ρ ρ

/-- The set of pure stabilizer projectors `|ψ⟩⟨ψ|` on `n` qubits (the vertices of `STAB_n`). -/
def stabProj (n : ℕ) : Set (Mat n) :=
  {P | ∃ ψ : Ket n, IsStabilizerState ψ ∧ P = proj ψ}

/-- Splitting `n + m` qubits into the first `n` and the last `m`:
`x ↦ (x ∘ castAdd m, x ∘ natAdd n)`. -/
def splitEquiv (n m : ℕ) : (Fin (n + m) → Bool) ≃ (Fin n → Bool) × (Fin m → Bool) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) Bool)

/-- The tensor product `A ⊗ B` of an `n`-qubit and an `m`-qubit operator, as an operator on
`n + m` qubits; `A` acts on the first `n` qubits. -/
def tensorQ {n m : ℕ} (A : Mat n) (B : Mat m) : Mat (n + m) :=
  Matrix.reindex (splitEquiv n m).symm (splitEquiv n m).symm (A ⊗ₖ B)

/-- The partial trace over the last `k` of `m + k` qubits (published `WildeQIT.partialTraceRight`
after splitting the qubits). -/
def ptraceRight {m k : ℕ} (A : Mat (m + k)) : Mat m :=
  WildeQIT.partialTraceRight (Matrix.reindex (splitEquiv m k) (splitEquiv m k) A)

/-- A Clifford unitary on `n` qubits (p. 2): a unitary `U` with `U P U† ` in the Pauli group for
every element `P` of the Pauli group. -/
def IsClifford {n : ℕ} (U : Mat n) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
    ∀ P ∈ pauliGroup (Fin n), U * P * star U ∈ pauliGroup (Fin n)

/-- `|0⟩ ∈ ℂ²` (`false` is `|0⟩`). -/
def ket0 : Bool → ℂ := fun b => if b then 0 else 1

/-- `|+⟩ = (|0⟩ + |1⟩)/√2`. -/
noncomputable def ketPlus : Bool → ℂ := fun _ => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- `|+i⟩ = (|0⟩ + i|1⟩)/√2`. -/
noncomputable def ketPlusI : Bool → ℂ := fun b =>
  if b then Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- `A ⊗ |0^{n-1}⟩⟨0^{n-1}|` for a single-qubit operator `A` acting on the first qubit
(qubit `0`), the other `n − 1` qubits projected on `|0⟩`. -/
noncomputable def embedFirst {n : ℕ} [NeZero n] (A : Matrix Bool Bool ℂ) : Mat n :=
  open Classical in
  Matrix.of fun x y =>
    if (∀ i : Fin n, i ≠ 0 → x i = false) ∧ (∀ i : Fin n, i ≠ 0 → y i = false) then
      A (x 0) (y 0)
    else 0

/-- The unnormalized post-measurement state on `A` (Theorem 6, p. 4; Appendix D, p. 14): apply the
unitary `U` to `ρ_AB`, measure `B` and keep the outcome with effect `E` (`0 ≤ E ≤ I`), then trace
out `B`: `Tr_B((I_A ⊗ E) U ρ U†)`. Its trace is the probability of the outcome. -/
def postSelectA {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    (U : Matrix (a × b) (a × b) ℂ) (E : Matrix b b ℂ) (ρ : Matrix (a × b) (a × b) ℂ) :
    Matrix a a ℂ :=
  WildeQIT.partialTraceRight (((1 : Matrix a a ℂ) ⊗ₖ E) * (U * ρ * star U))

end TriangleMagic
