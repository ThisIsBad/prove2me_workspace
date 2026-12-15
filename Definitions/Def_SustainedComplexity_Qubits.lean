import Mathlib

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace SustainedComplexity

open Classical

/-!
# Qubits, states, norms, partial traces, dynamics and time fractions

W. Lee, S. Pilatowsky-Cameo, S. Choi, *Sustained growth of quantum circuit complexity in many-body
Hamiltonian dynamics*, arXiv:2609.26885v2, SM Sec. I A (SM p. 2, PDF 11); p. 2 (PDF 2); SM p. 13
(PDF 22).

One qubit sits on each site of a finite site type `S`; `n = Fintype.card S`. Operators on
`(ℂ²)^{⊗S}` are complex matrices indexed by computational-basis configurations `S → Fin 2`.
-/

/-- Computational-basis configurations of qubits on the sites `S`. -/
abbrev Config (S : Type*) := S → Fin 2

/-- Operators on `(ℂ²)^{⊗S}` in the computational basis. -/
abbrev Op (S : Type*) := Matrix (Config S) (Config S) ℂ

/-- Vectors of `(ℂ²)^{⊗S}` (coefficients in the computational basis). -/
abbrev Vec (S : Type*) := Config S → ℂ

/-- A unit vector (a pure state): `∑ₓ |ψ(x)|² = 1`. -/
def IsUnitVec {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : Prop := ∑ x, ‖ψ x‖ ^ 2 = 1

/-- The inner product `⟨φ|ψ⟩ = ∑ₓ conj(φ x) ψ x`. -/
def braket {ι : Type*} [Fintype ι] (φ ψ : ι → ℂ) : ℂ := ∑ x, star (φ x) * ψ x

/-- The rank-one operator `|ψ⟩⟨ψ|`. -/
def ketbra {ι : Type*} (ψ : ι → ℂ) : Matrix ι ι ℂ := fun x y => ψ x * star (ψ y)

/-- The expectation value `⟨ψ|O|ψ⟩`. -/
def expect {ι : Type*} [Fintype ι] (ψ : ι → ℂ) (O : Matrix ι ι ℂ) : ℂ := braket ψ (O.mulVec ψ)

/-- A density matrix: positive semidefinite with unit trace. -/
def IsDensity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- The positive square root of a Hermitian matrix with nonnegative spectrum, through its spectral
decomposition `A = U diag(λ) U†` ↦ `U diag(√λ) U†` (`Real.sqrt` is `0` on negative reals; the
function is `0` on non-Hermitian input, which never occurs below: it is applied to positive
semidefinite matrices only). -/
def msqrt {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  if h : A.IsHermitian then
    (h.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => ((Real.sqrt (h.eigenvalues i) : ℝ) : ℂ)) *
      star (h.eigenvectorUnitary : Matrix ι ι ℂ)
  else 0

/-- Trace norm `‖X‖₁ = tr √(X†X)` (the sum of the singular values). -/
def traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : ℝ :=
  (msqrt (Xᴴ * X)).trace.re

/-- Trace distance `D(ρ, σ) = ½‖ρ − σ‖₁` (SM p. 2). -/
def traceDist {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  traceNorm (ρ - σ) / 2

/-- Operator norm `‖A‖_op = sup_{‖φ‖=1} ‖Aφ‖`, through the Euclidean operator norm. -/
def opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖

/-- The configuration of all sites that agrees with `a` on `A` and with `e` on `Aᶜ`. -/
def glue {S : Type*} [Fintype S] [DecidableEq S] (A : Finset S) (a : Config A)
    (e : Config ↥(Aᶜ : Finset S)) : Config S :=
  fun v => if h : v ∈ A then a ⟨v, h⟩ else e ⟨v, Finset.mem_compl.mpr h⟩

/-- Restriction of a configuration to the sites of `A`. -/
def restrict {S : Type*} (A : Finset S) (x : Config S) : Config A := fun v => x v.1

/-- The reduced operator `tr_{Aᶜ}(ρ)` on the qubits of `A` (partial trace over the complement). -/
def ptrace {S : Type*} [Fintype S] [DecidableEq S] (A : Finset S) (ρ : Op S) : Op A :=
  fun a a' => ∑ e : Config ↥(Aᶜ : Finset S), ρ (glue A a e) (glue A a' e)

/-- `O_A ⊗ I_{Aᶜ}`: an operator `O_A` on the qubits of `A` acting on the whole system. -/
def embedOp {S : Type*} [Fintype S] [DecidableEq S] (A : Finset S) (O : Op A) : Op S :=
  fun x y => O (restrict A x) (restrict A y) * (if ∀ v, v ∉ A → x v = y v then 1 else 0)

/-- The product operator `⊗_v σ_v` of single-qubit operators `σ_v`. -/
def prodOp {S : Type*} [Fintype S] (σ : S → Matrix (Fin 2) (Fin 2) ℂ) : Op S :=
  fun x y => ∏ v, σ v (x v) (y v)

/-- A product state: `σ = ⊗_v σ_v` with each `σ_v` a single-qubit density matrix (pure or mixed). -/
def IsProductState {S : Type*} [Fintype S] (σ : Op S) : Prop :=
  ∃ τ : S → Matrix (Fin 2) (Fin 2) ℂ, (∀ v, IsDensity (τ v)) ∧ σ = prodOp τ

/-- The time evolution operator `e^{−iHt}` (matrix exponential). -/
def evolution {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (t : ℝ) :
    Matrix ι ι ℂ :=
  NormedSpace.exp ((-((t : ℂ) * Complex.I)) • H)

/-- The evolved vector `|ψ(t)⟩ = e^{−iHt}|ψ⟩`. -/
def evolveVec {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (t : ℝ) (ψ : ι → ℂ) :
    ι → ℂ :=
  (evolution H t).mulVec ψ

/-- The fraction of `[0, T]` (Lebesgue outer measure divided by `T`) on which `P t` holds: the
uniform probability `Pr_{t∼[0,T]}[P t]`. -/
def timeFrac (P : ℝ → Prop) (T : ℝ) : ℝ :=
  (MeasureTheory.volume {t : ℝ | t ∈ Set.Icc 0 T ∧ P t}).toReal / T

/-- `Pr_t[P t] ≤ b` with `Pr_t` the `T → ∞` limit of the uniform probability over `[0, T]`,
stated without assuming the limit exists: `limsup_{T→∞} timeFrac P T ≤ b`. -/
def TimeFracLimsupLE (P : ℝ → Prop) (b : ℝ) : Prop :=
  ∀ b' : ℝ, b < b' → ∀ᶠ T in Filter.atTop, timeFrac P T ≤ b'

/-- `Pr_t[P t] > b`, stated without assuming the limit exists: `liminf_{T→∞} timeFrac P T > b`. -/
def TimeFracLiminfGT (P : ℝ → Prop) (b : ℝ) : Prop :=
  ∃ b' : ℝ, b < b' ∧ ∀ᶠ T in Filter.atTop, b' ≤ timeFrac P T

/-- The finite-time average `(1/T) ∫₀ᵀ f(t) dt`. -/
def timeAvg (f : ℝ → ℝ) (T : ℝ) : ℝ := (∫ t in (0 : ℝ)..T, f t) / T

/-- `E_t[f] ≤ b` with `E_t[·] = lim_{T→∞} (1/T)∫₀ᵀ (·) dt`, stated without assuming the limit
exists: `limsup_{T→∞} timeAvg f T ≤ b`. -/
def TimeAvgLimsupLE (f : ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ b' : ℝ, b < b' → ∀ᶠ T in Filter.atTop, timeAvg f T ≤ b'

end SustainedComplexity
