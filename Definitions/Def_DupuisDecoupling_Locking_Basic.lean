import Mathlib
import Definitions.Def_WildeQIT_traceNorm
import Definitions.Def_QFairEx_kronMap
import Definitions.Def_DupuisDecoupling_Decoupling_Basic

open Matrix
open scoped ComplexOrder Kronecker

set_option autoImplicit false

namespace DupuisDecoupling.Locking

/-!
# The locking state, measurements, quasi-measurements, ε-nets and locking schemes

Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1,
Notation (pp. ix–xi), §2.2 (p. 9), Chapter 6 (pp. 89–100), Definition I.1 (p. xviii).

* A system `A` is a finite type; its Hilbert space is `ℂ^A`, an operator on `A` is a
  `Matrix A A ℂ`, an operator on `A ⊗ B` is a `Matrix (A × B) (A × B) ℂ` (Kronecker
  convention, `A` first). `ψ = |ψ⟩⟨ψ|` for a vector `|ψ⟩`; `π^A = I^A/|A|`; `M · ρ = M ρ M†`.
* Trace norm `‖M‖₁ = Tr √(M†M)` (published `WildeQIT.traceNorm`, no factor `1/2`); partial
  traces are the published `QFairEx.ptraceLeft` / `QFairEx.ptraceRight`, and `T ⊗ I` is the
  published `QFairEx.kronMap`.
* A map with classical output `σ ↦ Σ_x Tr[W_x σ] |x⟩⟨x|` (`cqMap W`) covers the measurement
  superoperators `M^{C→X}` of p. 9 (POVM elements `W_x = N_x†N_x`), the complete measurements
  `M(σ) = Σ_x α_x |x⟩⟨ψ_x|σ|ψ_x⟩⟨x|` (p. 9, p. 95) and the quasi-measurements of
  Definition 6.3 (`W_x = (|C|/n) ψ_x`).
* `ρ^{MCK} = (1/N) Σ_m |m⟩⟨m|^M ⊗ |ψ_m⟩⟨ψ_m|^{CK}` (p. 92) for orthonormal `ψ_m`; the message
  register `M` is a finite type `μ` with `N = |μ|`.
* The quantity of Lemmas 6.3–6.4 and Theorem 6.6:
  `‖M(Tr_K[U · ρ^{MCK}]) − M(π^C) ⊗ ρ^M‖₁`, written with `M` first, `X` second.
-/

/-- `|ψ⟩` is normalized (a pure state): `⟨ψ|ψ⟩ = 1`. -/
def IsUnitVec {A : Type} [Fintype A] (ψ : A → ℂ) : Prop :=
  ∑ i, Complex.normSq (ψ i) = 1

/-- `{|ψ_m⟩}` is an orthonormal family: `⟨ψ_i|ψ_j⟩ = δ_{ij}`. -/
def IsOrthonormalFamily {μ A : Type} [Fintype A] [DecidableEq μ] (ψ : μ → A → ℂ) : Prop :=
  ∀ i j, ∑ a, star (ψ i a) * ψ j a = if i = j then 1 else 0

/-- A density operator (state), an element of `D(A)` (p. x): positive semidefinite, trace one. -/
def IsDensity {A : Type} [Fintype A] (ρ : Matrix A A ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A POVM `{E_x}_{x ∈ X}` on `A`: `E_x ⩾ 0` and `Σ_x E_x = I`. -/
def IsPOVM {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] (E : X → Matrix A A ℂ) : Prop :=
  (∀ x, (E x).PosSemidef) ∧ ∑ x, E x = 1

/-- The map with classical output `σ ↦ Σ_x Tr[W_x σ] |x⟩⟨x|^X`. For a POVM `W = E` this is the
measurement superoperator `M^{C→X}(σ) = Σ_x |x⟩⟨x| ⊗ N_x σ N_x†` (p. 9) with the quantum residue
traced out; for `W_x = α_x ψ_x` it is the complete measurement `Σ_x α_x |x⟩⟨ψ_x|σ|ψ_x⟩⟨x|`. -/
def cqMap {X A : Type} [Fintype A] [DecidableEq X] (W : X → Matrix A A ℂ) (σ : Matrix A A ℂ) :
    Matrix X X ℂ :=
  Matrix.diagonal fun x => (W x * σ).trace

/-- **Complete measurement** `M^{C→X}` (p. 9: all `N_x` of rank one; p. 95):
`M(σ) = Σ_x α_x |x⟩⟨ψ_x|σ|ψ_x⟩⟨x|` with `α_x ⩾ 0`, `ψ_x` pure states and
`Σ_x α_x |ψ_x⟩⟨ψ_x| = I^C` (trace preservation). -/
def IsCompleteMeasurement {X A : Type} [Fintype X] [Fintype A] [DecidableEq A]
    (α : X → ℝ) (ψ : X → A → ℂ) : Prop :=
  (∀ x, 0 ≤ α x) ∧ (∀ x, IsUnitVec (ψ x)) ∧ ∑ x, ((α x : ℂ)) • DupuisDecoupling.Decoupling.proj (ψ x) = 1

/-- The POVM elements `α_x |ψ_x⟩⟨ψ_x|` of a complete measurement, so that the measurement
superoperator is `cqMap (completeWeights α ψ)`. -/
def completeWeights {X A : Type} (α : X → ℝ) (ψ : X → A → ℂ) : X → Matrix A A ℂ :=
  fun x => ((α x : ℂ)) • DupuisDecoupling.Decoupling.proj (ψ x)

/-- **Definition 6.3 (Quasi-measurement)**, p. 92: the sequence `(|ψ_x⟩)_{x=1}^n` of pure states
defines an `(n, k)`-quasi-measurement `M(σ) = (|C|/n) Σ_{x=1}^n |x⟩⟨ψ_x|σ|ψ_x⟩⟨x|` when
`(|C|/n) Σ_x |ψ_x⟩⟨ψ_x| ⩽ k I^C`. -/
def IsQuasiMeasurement {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} (k : ℝ)
    (ψ : Fin n → C → ℂ) : Prop :=
  (∀ x, IsUnitVec (ψ x)) ∧
    ((k : ℂ) • (1 : Matrix C C ℂ) -
      ((Fintype.card C : ℂ) / (n : ℂ)) • ∑ x, DupuisDecoupling.Decoupling.proj (ψ x)).PosSemidef

/-- The weights `(|C|/n) |ψ_x⟩⟨ψ_x|` of the superoperator `M_q(σ) = (|C|/n) Σ_x |x⟩⟨ψ_x|σ|ψ_x⟩⟨x|`
attached to a sequence `q = (|ψ_x⟩)_{x=1}^n` (Definition 6.3; `M_q`, p. 94). -/
noncomputable def quasiWeights {C : Type} [Fintype C] {n : ℕ} (ψ : Fin n → C → ℂ) :
    Fin n → Matrix C C ℂ :=
  fun x => ((Fintype.card C : ℂ) / (n : ℂ)) • DupuisDecoupling.Decoupling.proj (ψ x)

/-- **Definition I.1 (ε-net)**, p. xviii: a set `𝔑` of pure states of `A` such that every
normalized `|ψ⟩` has some `|φ⟩ ∈ 𝔑` with `‖|ψ⟩ − |φ⟩‖₂ ⩽ ε/2` and `‖ψ − φ‖₁ ⩽ ε`. -/
def IsEpsNet {A : Type} [Fintype A] [DecidableEq A] (ε : ℝ) (𝔑 : Set (A → ℂ)) : Prop :=
  (∀ φ ∈ 𝔑, IsUnitVec φ) ∧
    ∀ ψ : A → ℂ, IsUnitVec ψ → ∃ φ ∈ 𝔑,
      DupuisDecoupling.Decoupling.vecNorm (ψ - φ) ≤ ε / 2 ∧ WildeQIT.traceNorm (DupuisDecoupling.Decoupling.proj ψ - DupuisDecoupling.Decoupling.proj φ) ≤ ε

/-- A sequence `(|φ_x⟩)_{x=1}^n` is **ε-close to an `(n, k)`-quasi-measurement** (p. 94) if some
`(n, k)`-quasi-measurement `(|ψ_x⟩)` has `‖ψ_x − φ_x‖₁ ⩽ ε` for all `x`. -/
def IsEpsCloseToQuasi {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} (ε k : ℝ)
    (φ : Fin n → C → ℂ) : Prop :=
  ∃ ψ : Fin n → C → ℂ, IsQuasiMeasurement k ψ ∧
    ∀ x, WildeQIT.traceNorm (DupuisDecoupling.Decoupling.proj (ψ x) - DupuisDecoupling.Decoupling.proj (φ x)) ≤ ε

/-- The locking state `ρ^{MCK} = (1/N) Σ_m |m⟩⟨m|^M ⊗ |ψ_m⟩⟨ψ_m|^{CK}` (p. 92), `N = |μ|`, as an
operator on `M ⊗ (C ⊗ K)`. -/
noncomputable def lockingState {μ C K : Type} [Fintype μ] [DecidableEq μ]
    (ψ : μ → C × K → ℂ) : Matrix (μ × (C × K)) (μ × (C × K)) ℂ :=
  ∑ m, ((Fintype.card μ : ℂ))⁻¹ • (Matrix.single m m (1 : ℂ) ⊗ₖ DupuisDecoupling.Decoupling.proj (ψ m))

/-- `U · ρ^{MCK} = (I^M ⊗ U^{CK}) ρ^{MCK} (I^M ⊗ U^{CK})†` (Notation, p. x). -/
def conjCK {μ C K : Type} [Fintype μ] [DecidableEq μ] [Fintype C] [Fintype K]
    (U : Matrix (C × K) (C × K) ℂ) (ρ : Matrix (μ × (C × K)) (μ × (C × K)) ℂ) :
    Matrix (μ × (C × K)) (μ × (C × K)) ℂ :=
  ((1 : Matrix μ μ ℂ) ⊗ₖ U) * ρ * ((1 : Matrix μ μ ℂ) ⊗ₖ U)ᴴ

/-- The partial trace `Tr_K` of an operator on `M ⊗ (C ⊗ K)`, an operator on `M ⊗ C`. -/
def ptraceKey {μ C K : Type} [Fintype K] (X : Matrix (μ × (C × K)) (μ × (C × K)) ℂ) :
    Matrix (μ × C) (μ × C) ℂ :=
  Matrix.of fun p q => ∑ a, X (p.1, (p.2, a)) (q.1, (q.2, a))

/-- The locking deviation of Lemmas 6.3–6.4 and Theorem 6.6 (pp. 92–96):
`‖M(Tr_K[U · ρ^{MCK}]) − M(π^C) ⊗ ρ^M‖₁` for the map `M = cqMap W` acting on `C`, with
`ρ^M = Tr_{CK} ρ^{MCK}`; the operators live on `M ⊗ X`. -/
noncomputable def lockingDeviation {μ C K X : Type} [Fintype μ] [DecidableEq μ] [Fintype C]
    [DecidableEq C] [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
    (ψ : μ → C × K → ℂ) (U : Matrix (C × K) (C × K) ℂ) (W : X → Matrix C C ℂ) : ℝ :=
  WildeQIT.traceNorm
    (QFairEx.kronMap id (cqMap W) (ptraceKey (conjCK U (lockingState ψ))) -
      QFairEx.ptraceRight (lockingState ψ) ⊗ₖ cqMap W (DupuisDecoupling.Decoupling.maxMixed C))

/-- `ω^{MC} = (1/N) Σ_i |i⟩⟨i|^M ⊗ ρ_i^C` (Definition 6.2 and Lemma 6.1, pp. 90–91), with
`ρ_i^C = Tr_K ρ_i^{CK}`. -/
noncomputable def omegaMC {μ C K : Type} [Fintype μ] [DecidableEq μ] [Fintype K]
    (ρ : μ → Matrix (C × K) (C × K) ℂ) : Matrix (μ × C) (μ × C) ℂ :=
  ∑ i, ((Fintype.card μ : ℂ))⁻¹ • (Matrix.single i i (1 : ℂ) ⊗ₖ QFairEx.ptraceRight (ρ i))

/-- **Definition 6.2 (ε-locking scheme)**, p. 90: the states `{ρ_m^{CK}}` satisfy
`‖ρ_i^{CK} − ρ_j^{CK}‖₁ = 2` for `i ≠ j`, and every complete measurement superoperator
`M^{C→X}` has `‖M(ω^{MC}) − M(π^C) ⊗ ω^M‖₁ ⩽ ε` (`ω^M = Tr_C ω^{MC}`). -/
def IsLockingScheme {μ C K : Type} [Fintype μ] [DecidableEq μ] [Fintype C] [DecidableEq C]
    [Fintype K] [DecidableEq K] (ε : ℝ) (ρ : μ → Matrix (C × K) (C × K) ℂ) : Prop :=
  (∀ m, IsDensity (ρ m)) ∧
    (∀ i j, i ≠ j → WildeQIT.traceNorm (ρ i - ρ j) = 2) ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (α : X → ℝ) (φ : X → C → ℂ),
      IsCompleteMeasurement α φ →
        WildeQIT.traceNorm
          (QFairEx.kronMap id (cqMap (completeWeights α φ)) (omegaMC ρ) -
            QFairEx.ptraceRight (omegaMC ρ) ⊗ₖ cqMap (completeWeights α φ) (DupuisDecoupling.Decoupling.maxMixed C)) ≤ ε

/-- `η(x) = −x log x` with `log` to base 2 and `η(0) = 0` (p. 91). -/
noncomputable def eta (x : ℝ) : ℝ :=
  -x * Real.logb 2 x

/-- Shannon entropy in bits `H(p) = Σ_i η(p_i)` of a finitely supported distribution. -/
noncomputable def shannon {ι : Type} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ i, eta (p i)

/-- Mutual information `I(X;Y) = H(X) + H(Y) − H(XY)` in bits of a joint distribution `P(x, y)`
(Definition 2.6 for classical registers). -/
noncomputable def mutualInfo {X Y : Type} [Fintype X] [Fintype Y] (P : X → Y → ℝ) : ℝ :=
  shannon (fun x => ∑ y, P x y) + shannon (fun y => ∑ x, P x y) -
    shannon (fun z : X × Y => P z.1 z.2)

/-- The joint outcome distribution `P(x, y) = Tr[(A_x ⊗ B_y) ρ^{AB}]` of measurements
`{A_x}` on `A` and `{B_y}` on `B`: the classical state `(𝒜 ⊗ ℬ)(ρ)` of Definition 6.1 (p. 90). -/
noncomputable def measJoint {X Y A B : Type} [Fintype A] [Fintype B]
    (EA : X → Matrix A A ℂ) (EB : Y → Matrix B B ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :
    X → Y → ℝ :=
  fun x y => ((EA x ⊗ₖ EB y) * ρ).trace.re

end DupuisDecoupling.Locking
