import Mathlib

open Matrix
open scoped ComplexOrder Kronecker

namespace AntisymEnt

/-!
# Finite-dimensional systems, states, entropy in bits, and the Werner states `α_d`, `σ_d`

Christandl, Schuch, Winter, *Entanglement of the Antisymmetric State*, arXiv:0910.4151v5,
p. 1 (the setting), p. 2 and p. 5 (Werner states, `α_d`, `σ_d`), p. 3 (`H(σ) = −Tr σ log₂ σ`).

* A system with a finite basis `ι` has operators `Matrix ι ι ℂ`; a bipartite system `A|B` with
  local bases `α`, `β` has basis `α × β` (Alice's index first).
* A **state** (density matrix) is positive semidefinite with trace one.
* `bipPow ρ n` is `ρ^{⊗n}` regrouped as `A^n | B^n`: its basis is `(Fin n → α) × (Fin n → β)`,
  with entry `∏ᵢ ρ (x i, y i) (x' i, y' i)`. `kronPow M n` is `M^{⊗n}` on `Fin n → ι`.
* `traceB`, `traceA` are the partial traces of a bipartite operator; `ptransposeB` is the partial
  transpose of the second factor.
* `vnEntropy ρ = −Tr ρ log₂ ρ = Σᵢ η(λᵢ)/ln 2` (bits, `η(x) = −x ln x`, `η(0) = 0`), computed
  from the eigenvalues of a Hermitian matrix.
* `traceNorm X = Tr |X| = Σ` of the singular values of `X` (unhalved, as the paper's `‖·‖₁`).
* `swapOp d` is the flip `F` of `ℂ^d ⊗ ℂ^d`; `antisymProj d = (1 − F)/2`, `symProj d = (1 + F)/2`;
  `alphaState d = (2/(d(d−1)))·P_∧` and `sigmaState d = (2/(d(d+1)))·P_sym`.
* `ebit` is `|ψ⟩⟨ψ|` with `|ψ⟩ = (|00⟩ + |11⟩)/√2` on `ℂ² ⊗ ℂ²`.
-/

/-- Operators on the system with basis `ι`. -/
abbrev Op (ι : Type*) := Matrix ι ι ℂ

/-- A state (density matrix): positive semidefinite with trace one. -/
def IsState {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- `ρ^{⊗n}` of a bipartite operator, regrouped as `A^n | B^n`. -/
def bipPow {α β : Type*} (ρ : Matrix (α × β) (α × β) ℂ) (n : ℕ) :
    Matrix ((Fin n → α) × (Fin n → β)) ((Fin n → α) × (Fin n → β)) ℂ :=
  fun x y => ∏ i, ρ (x.1 i, x.2 i) (y.1 i, y.2 i)

/-- `M^{⊗n}` on `(ℂ^ι)^{⊗n}`, basis `Fin n → ι`. -/
def kronPow {ι : Type*} (M : Matrix ι ι ℂ) (n : ℕ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  fun x y => ∏ i, M (x i) (y i)

/-- `M_1 ⊗ ⋯ ⊗ M_n` on `(ℂ^ι)^{⊗n}`. -/
def kronProd {ι : Type*} {n : ℕ} (M : Fin n → Matrix ι ι ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  fun x y => ∏ i, M i (x i) (y i)

/-- Partial trace over the second factor: `Tr_B`. -/
def traceB {α β : Type*} [Fintype β] (ρ : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  fun a a' => ∑ b, ρ (a, b) (a', b)

/-- Partial trace over the first factor: `Tr_A`. -/
def traceA {α β : Type*} [Fintype α] (ρ : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  fun b b' => ∑ a, ρ (a, b) (a, b')

/-- Partial transpose of the second factor: `⟨a b|X^Γ|a' b'⟩ = ⟨a b'|X|a' b⟩`. -/
def ptransposeB {α β : Type*} (X : Matrix (α × β) (α × β) ℂ) : Matrix (α × β) (α × β) ℂ :=
  fun x y => X (x.1, y.2) (y.1, x.2)

/-- The pure state `|φ⟩⟨φ|` of a vector `φ`. -/
def pureOp {ι : Type*} (φ : ι → ℂ) : Matrix ι ι ℂ :=
  vecMulVec φ (star φ)

/-- A unit vector: `Σ |φ_i|² = 1`. -/
def IsUnit' {ι : Type*} [Fintype ι] (φ : ι → ℂ) : Prop :=
  ∑ i, Complex.normSq (φ i) = 1

/-- The von Neumann entropy in bits, `H(ρ) = −Tr ρ log₂ ρ = Σᵢ η(λᵢ)/ln 2` with `η(x) = −x ln x`
(`η(0) = 0`), from the eigenvalues of a Hermitian matrix. It is `0` on a non-Hermitian matrix,
which never occurs: it is only applied to states and their marginals. -/
noncomputable def vnEntropy {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  if h : ρ.IsHermitian then (∑ i, Real.negMulLog (h.eigenvalues i)) / Real.log 2 else 0

/-- The trace norm `‖X‖₁ = Tr |X| = Σᵢ √(λᵢ(X†X))`, the sum of the singular values (unhalved). -/
noncomputable def traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : ℝ :=
  ∑ i, Real.sqrt ((isHermitian_conjTranspose_mul_self X).eigenvalues i)

/-- The purity `Tr σ²` (real part; `σ` Hermitian in every use). -/
noncomputable def purity {ι : Type*} [Fintype ι] (σ : Matrix ι ι ℂ) : ℝ :=
  (σ * σ).trace.re

/-- The binary entropy in bits, `h(ε) = −ε log₂ ε − (1−ε) log₂ (1−ε)`. -/
noncomputable def binEntropyBits (ε : ℝ) : ℝ :=
  Real.binEntropy ε / Real.log 2

/-- The flip `F` of `ℂ^d ⊗ ℂ^d`: `F |i j⟩ = |j i⟩`. -/
def swapOp (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun x y => if x = y.swap then 1 else 0

/-- The projector onto the antisymmetric subspace `∧²ℂ^d`, `P_∧ = (1 − F)/2`. -/
noncomputable def antisymProj (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (1 / 2 : ℂ) • (1 - swapOp d)

/-- The projector onto the symmetric subspace, `P_sym = (1 + F)/2`. -/
noncomputable def symProj (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (1 / 2 : ℂ) • (1 + swapOp d)

/-- The antisymmetric Werner state `α_d = (2/(d(d−1))) P_∧` (p. 5), a state for `d ≥ 2`. -/
noncomputable def alphaState (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ((2 : ℂ) / ((d : ℂ) * ((d : ℂ) - 1))) • antisymProj d

/-- The symmetric Werner state `σ_d = (2/(d(d+1))) P_sym` (p. 5). -/
noncomputable def sigmaState (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ((2 : ℂ) / ((d : ℂ) * ((d : ℂ) + 1))) • symProj d

/-- The ebit `ψ = |ψ⟩⟨ψ|`, `|ψ⟩ = (|00⟩ + |11⟩)/√2` on `ℂ² ⊗ ℂ²` (p. 1). -/
noncomputable def ebit : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pureOp (fun x => if x.1 = x.2 then ((Real.sqrt 2 : ℂ))⁻¹ else 0)

end AntisymEnt
