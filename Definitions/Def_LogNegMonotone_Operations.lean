import Mathlib
import Definitions.Def_QAlgorithms_Defs_Channel
import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_QAlgorithms_Defs_EntanglementNegativity
import Definitions.Def_QAlgorithms_Papers_Independent_Independent1_P07_Model

open scoped Matrix ComplexOrder

noncomputable section

namespace LogNegMonotone

/-!
# Positive, completely positive and CP-PPT maps; trace-preserving CP-PPT instruments

M. B. Plenio, *The logarithmic negativity: A full entanglement monotone that is not convex*,
arXiv:quant-ph/0505071v2, p. 1 (Eq. (1), PPT-operations [12]), p. 2 (Eqs. (2)-(3)),
p. 3 (proof of the Lemma, Eqs. (7)-(8)).

Matrices are indexed by finite types in a fixed product basis; a bipartite operator on
`A ⊗ B` is a `Matrix (A × B) (A × B) ℂ`, party `A` first. The partial transpose `Γ` on party `A`
is the published `QAlgorithms.Entanglement.partialTransposeFirst`
(`(X^Γ)_{(a,b),(a',b')} = X_{(a',b),(a,b')}`), the trace norm `‖X‖₁ = Re tr √(X†X)` is the
published `QAlgorithms.traceNorm`, the negativity `N(ρ) = (‖ρ^Γ‖₁ − 1)/2` is the published
`QAlgorithms.Entanglement.negativity`, and the logarithmic negativity `LN(ρ) = log₂ ‖ρ^Γ‖₁` is the
published `QAlgorithms.Papers.Independent.Independent1.P07.logNeg`.
-/

open QAlgorithms QAlgorithms.Entanglement

/-- The operator absolute value `|X| = √(X†X)` (p. 2: `‖A‖₁ = tr|A| = tr √(A†A)`). -/
def matAbs {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc Real.sqrt (Xᴴ * X)

/-- The partial-transpose conjugate `Ψ^Γ = Γ ∘ Ψ ∘ Γ` of a map between bipartite matrix spaces
(p. 3, Eq. (8): `tr|(Ψ_i(ρ))^Γ| = tr|Ψ_i^Γ(ρ^Γ)|`). -/
def conjPT {A B A' B' : Type*}
    (Ψ : Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ) :
    Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ :=
  fun X => partialTransposeFirst (Ψ (partialTransposeFirst X))

/-- A map is positive if it sends positive semidefinite matrices to positive semidefinite
matrices (p. 3, before Eq. (7): "Ψ maps positive states to positive states"). Linearity is
supplied separately (the maps of the mission are `ℂ`-linear maps). -/
def IsPositiveMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Ψ : Matrix ι ι ℂ → Matrix κ κ ℂ) : Prop :=
  ∀ X : Matrix ι ι ℂ, X.PosSemidef → (Ψ X).PosSemidef

/-- A map is completely positive if `id_k ⊗ Ψ` is positive for every finite ancilla dimension
`k` (the published `QAlgorithms.idTensorSuperop` applies `Ψ` to every block of a matrix on
`Fin k × ι`). -/
def IsCompletelyPositive {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Ψ : Matrix ι ι ℂ → Matrix κ κ ℂ) : Prop :=
  ∀ k : ℕ, IsPositiveMap (idTensorSuperop (R := Fin k) Ψ)

/-- A map is trace preserving if `tr Ψ(X) = tr X` for every matrix `X`. -/
def IsTracePreserving {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Ψ : Matrix ι ι ℂ → Matrix κ κ ℂ) : Prop :=
  ∀ X : Matrix ι ι ℂ, (Ψ X).trace = X.trace

/-- A CP-PPT map in the sense of Rains (Ref. [12], used on p. 3): `Ψ` and its partial-transpose
conjugate `Γ ∘ Ψ ∘ Γ` are both completely positive. No trace condition is imposed on `Ψ`. -/
def IsCPPTMap {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    (Ψ : Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ) : Prop :=
  IsCompletelyPositive Ψ ∧ IsCompletelyPositive (conjPT Ψ)

/-- A general trace-preserving CP-PPT operation with outcomes in a finite set `ι` (p. 3:
"a general CP-PPT operation that maps ρ to ρ_i = Ψ_i(ρ)/tr Ψ_i(ρ) with probability
p_i = tr Ψ_i(ρ) such that all the Ψ_i are CP-PPT maps and Σ_i Ψ_i is trace preserving").
Each `Ψ i` is a `ℂ`-linear map from operators on `A ⊗ B` to operators on `A' ⊗ B'`; the input
and output dimensions may differ, and only the sum is trace preserving. -/
def IsCPPTInstrument {A B A' B' ι : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [Fintype ι]
    (Ψ : ι → Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A' × B') (A' × B') ℂ) : Prop :=
  (∀ i, IsCPPTMap (Ψ i)) ∧ IsTracePreserving (fun X => ∑ i, Ψ i X)

/-- The selective average `Σ_i p_i E(ρ_i)` of Eq. (1) over the subnormalized outcomes `X i`
(`X i = Ψ_i(ρ)`): `p_i = Re tr X_i`, `ρ_i = X_i / p_i`; an outcome with `p_i = 0` has no
post-measurement state and contributes `0` (the convention of the published
`P07.selectiveAverage`, here over a finite index type). -/
def instrumentAverage {ι κ : Type*} [Fintype ι] [Fintype κ] (E : Matrix κ κ ℂ → ℝ)
    (X : ι → Matrix κ κ ℂ) : ℝ :=
  ∑ i, if 0 < (X i).trace.re then (X i).trace.re * E (((X i).trace.re : ℂ)⁻¹ • X i) else 0

/-- Appending a local ancilla `C` in the pure state `|φ⟩` on Alice's side (Ref. [39] i), p. 4):
`|φ⟩⟨φ| ⊗ ρ` on `(C ⊗ A) ⊗ B`. -/
def appendAncillaA {C A B : Type*} (φ : C → ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix ((C × A) × B) ((C × A) × B) ℂ :=
  Matrix.of fun p q => φ p.1.1 * star (φ q.1.1) * ρ (p.1.2, p.2) (q.1.2, q.2)

/-- Appending a local ancilla `C` in the pure state `|φ⟩` on Bob's side (Ref. [39] i), p. 4):
`ρ ⊗ |φ⟩⟨φ|` on `A ⊗ (B ⊗ C)`. -/
def appendAncillaB {A B C : Type*} (φ : C → ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  Matrix.of fun p q => ρ (p.1, p.2.1) (q.1, q.2.1) * φ p.2.2 * star (φ q.2.2)

/-- Tracing out an ancilla `C` held by Alice (Ref. [39] iv), p. 4): `tr_C` of an operator on
`(C ⊗ A) ⊗ B`. -/
def traceOutAncillaA {C A B : Type*} [Fintype C] (ρ : Matrix ((C × A) × B) ((C × A) × B) ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q => ∑ c : C, ρ ((c, p.1), p.2) ((c, q.1), q.2)

/-- Tracing out an ancilla `C` held by Bob (Ref. [39] iv), p. 4): `tr_C` of an operator on
`A ⊗ (B ⊗ C)`. -/
def traceOutAncillaB {A B C : Type*} [Fintype C] (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q => ∑ c : C, ρ (p.1, (p.2, c)) (q.1, (q.2, c))

/-- The selective average of the identity instrument with one outcome is `E(ρ)` on a state. -/
example {κ : Type*} [Fintype κ] (E : Matrix κ κ ℂ → ℝ) (ρ : Matrix κ κ ℂ)
    (hρ : ρ.trace = 1) : instrumentAverage E (fun _ : Unit => ρ) = E ρ := by
  simp [instrumentAverage, hρ]

end LogNegMonotone
