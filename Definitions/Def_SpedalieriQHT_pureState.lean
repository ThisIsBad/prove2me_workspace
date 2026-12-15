import Mathlib

namespace SpedalieriQHT

/-- The pure-state operator `|ψ⟩⟨ψ|`, i.e. `x ↦ ⟨ψ|x⟩ ψ`.

Spedalieri–Braunstein, arXiv:1407.0884v3, Sec. III, p.3 ("ρ0 = |ψ0⟩⟨ψ0|", and in (21)
"ρ0 = |ψ0⟩⟨ψ0| and ρ1 = |ψ1⟩⟨ψ1|").

**Formalization Note.** Mathlib's `InnerProductSpace.rankOne ℂ ψ ψ`, which maps `x` to
`⟪ψ, x⟫ • ψ` (Mathlib's inner product is conjugate-linear in the first argument, so
`⟪ψ, x⟫ = ⟨ψ|x⟩`). The unit norm `‖ψ‖ = 1` that makes this a state is a hypothesis of each
theorem, not part of the definition. -/
noncomputable def pureState {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ : H) : H →L[ℂ] H :=
  InnerProductSpace.rankOne ℂ ψ ψ

end SpedalieriQHT
