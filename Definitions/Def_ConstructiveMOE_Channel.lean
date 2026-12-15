import Mathlib

open Matrix
open scoped ComplexOrder

/-!
# Quantum channels, tensor products of maps, normalized trace and Bell states

Shou–Gorshkov, arXiv:2609.23946v2, Section 2, p. 3 (channels); p. 4 and Proposition 4.3, p. 9
(Bell states `|Ω_s⟩`); (3.6), p. 6 and (B.18), p. 16 (normalized traces `τ_d`, `τ_D`).

A quantum channel `Φ : M_d(C) → M_k(C)` is a linear map which is completely positive and trace
preserving: `Φ ⊗ id_s` maps positive semidefinite matrices to positive semidefinite matrices for
any auxiliary dimension `s`, and `Tr Φ(ρ) = Tr ρ` (p. 3). Maps are functions on matrices; linearity
is a separate clause of `IsChannel`. The tensor product `Φ ⊗ Ψ` of two maps acts on
`M_n ⊗ M_{n'} = M_{n × n'}` (Kronecker indexing) through matrix units,
`(Φ ⊗ Ψ)(X) = Σ X_{(a,c),(b,e)} Φ(E_ab) ⊗ Ψ(E_ce)`, which is the tensor product of linear maps
on all of `M_n ⊗ M_{n'}` (entangled inputs included).
-/

namespace ConstructiveMOE

noncomputable section

/-- The tensor product `Φ ⊗ Ψ` of two maps on matrices, defined through matrix units:
`(Φ ⊗ Ψ)(X) = Σ_{a,b,c,e} X_{(a,c),(b,e)} Φ(E_ab) ⊗ Ψ(E_ce)` (Kronecker product). -/
def tensorMap {n n' k k' : Type*} [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (Φ : Matrix n n ℂ → Matrix k k ℂ) (Ψ : Matrix n' n' ℂ → Matrix k' k' ℂ)
    (X : Matrix (n × n') (n × n') ℂ) : Matrix (k × k') (k × k') ℂ :=
  ∑ a, ∑ b, ∑ c, ∑ e,
    X (a, c) (b, e) • Matrix.kroneckerMap (· * ·) (Φ (Matrix.single a b 1)) (Ψ (Matrix.single c e 1))

/-- Complete positivity (p. 3): for every auxiliary dimension `s`, `Φ ⊗ id_s` maps positive
semidefinite matrices to positive semidefinite matrices. -/
def IsCompletelyPositive {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (Φ : Matrix n n ℂ → Matrix k k ℂ) : Prop :=
  ∀ (s : ℕ) (X : Matrix (n × Fin s) (n × Fin s) ℂ), X.PosSemidef →
    (tensorMap Φ (id : Matrix (Fin s) (Fin s) ℂ → Matrix (Fin s) (Fin s) ℂ) X).PosSemidef

/-- A quantum channel (p. 3): a linear, completely positive and trace preserving map. -/
def IsChannel {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (Φ : Matrix n n ℂ → Matrix k k ℂ) : Prop :=
  IsLinearMap ℂ Φ ∧ IsCompletelyPositive Φ ∧ ∀ ρ : Matrix n n ℂ, (Φ ρ).trace = ρ.trace

/-- The rank-one matrix `|x⟩⟨x|`. -/
def pureState {n : Type*} (x : n → ℂ) : Matrix n n ℂ := Matrix.vecMulVec x (star x)

/-- The Bell vector `|Ω_s⟩ = s^{-1/2} Σ_j |j⟩ ⊗ |j⟩` on `C^s ⊗ C^s`, `s = |n|`, in the standard
basis of `C^n` (Proposition 4.3, p. 9). -/
def bellVec (n : Type*) [Fintype n] [DecidableEq n] : n × n → ℂ :=
  fun x => if x.1 = x.2 then ((Real.sqrt (Fintype.card n) : ℝ) : ℂ)⁻¹ else 0

/-- The normalized trace `τ_d(T) = Tr(T)/d`, `d = |n|` ((3.6), p. 6; `τ_D`, p. 16). -/
def ntr {n : Type*} [Fintype n] (T : Matrix n n ℂ) : ℂ :=
  T.trace / (Fintype.card n : ℂ)

end

end ConstructiveMOE
