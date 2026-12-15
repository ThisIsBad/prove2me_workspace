import Mathlib

set_option autoImplicit false

namespace ClonableQMASep.Main

open scoped ComplexConjugate Matrix ComplexOrder

/-- The **trace norm** `‖A‖₁ = Tr √(A†A)`, the sum of the singular values of `A`. -/
noncomputable def traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i)

/-- The **trace distance** `D(ρ, σ) = ½ ‖ρ − σ‖₁`. -/
noncomputable def traceDist {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  traceNorm (ρ - σ) / 2

/-- A **density operator**: positive semidefinite with unit trace. -/
def IsDensity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A **quantum channel** (CPTP map) from operators on `ℂ^ι` to operators on `ℂ^κ`, in Kraus
form: `Φ(ρ) = ∑_k K_k ρ K_k†` for finitely many `K_k` with `∑_k K_k† K_k = I`. -/
def IsChannel {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) : Prop :=
  ∃ (m : ℕ) (K : Fin m → Matrix κ ι ℂ), ∑ k, (K k)ᴴ * K k = 1 ∧
    ∀ ρ, Φ ρ = ∑ k, K k * ρ * (K k)ᴴ

/-- The pure density operator `|v⟩⟨v|`. -/
noncomputable def pureDM {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => v i * conj (v j)

/-- The states `ρ_0, ρ_1, …` of a chain of quantum operations: `ρ_{t+1} = Ψ_t(Φ_t(ρ_t))`, where
`Φ_t` is the `t`-th subroutine and `Ψ_t` an arbitrary operation interleaved after it (the
dimensions `d_t`, `e_t` may change from step to step). -/
noncomputable def chainState {d e : ℕ → Type}
    (Φ : ∀ t, Matrix (d t) (d t) ℂ → Matrix (e t) (e t) ℂ)
    (Ψ : ∀ t, Matrix (e t) (e t) ℂ → Matrix (d (t + 1)) (d (t + 1)) ℂ)
    (ρ₀ : Matrix (d 0) (d 0) ℂ) : ∀ t, Matrix (d t) (d t) ℂ
  | 0 => ρ₀
  | t + 1 => Ψ t (Φ t (chainState Φ Ψ ρ₀ t))

end ClonableQMASep.Main
