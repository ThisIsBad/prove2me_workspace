import Definitions.Def_WildeQIT_traceNorm

/-!
Wilde, *Quantum Information Theory* (2nd ed.), §9.2.3, eq. (9.99)/(9.100) ("fidelity-l1"):
the fidelity of two density operators is `F(ρ, σ) = ‖√ρ √σ‖₁²`, the root fidelity is
`√F(ρ, σ) = ‖√ρ √σ‖₁`. By Uhlmann's theorem (Theorem 9.2.1) this equals the maximum overlap of
purifications (Definition 9.2.3), and it is the definition used in Exercises 9.2.4–9.2.8,
Property 9.2.1 and Lemma 9.2.1.
-/

open Matrix
open scoped MatrixOrder

namespace WildeQIT

/-- **Root fidelity** `√F(ρ, σ) = ‖√ρ √σ‖₁`, with `√·` Mathlib's positive square root
`CFC.sqrt` and `‖·‖₁` the trace norm (Definition 9.1.1). -/
noncomputable def rootFidelity {n : Type} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) : ℝ :=
  traceNorm (CFC.sqrt ρ * CFC.sqrt σ)

/-- **Fidelity** `F(ρ, σ) = ‖√ρ √σ‖₁²` (Wilde eq. "fidelity-l1", §9.2.3). -/
noncomputable def fidelity {n : Type} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) : ℝ :=
  rootFidelity ρ σ ^ 2

/-- The square relation between fidelity and root fidelity, `F = (√F)²`. -/
theorem fidelity_eq_rootFidelity_sq {n : Type} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) :
    fidelity ρ σ = rootFidelity ρ σ ^ 2 := rfl

end WildeQIT
