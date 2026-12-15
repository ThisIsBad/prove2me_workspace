import Mathlib

namespace OptimalSignalEnsembles

/-- The **average state** `ρ̄ = ∑ₖ pₖ ρₖ` of a finite ensemble with weights `p : Fin n → ℝ`
and members `ρ : Fin n → Matrix d d ℂ`.

Schumacher–Westmoreland, *Optimal signal ensembles*, arXiv:quant-ph/9912122v1, Sec. 1, p.1
("an average density operator ρ = Σ_k p_k ρ_k"); also (11), p.6.

**Formalization Note.** An ensemble with `n` members is indexed by `Fin n`; the real weights
are cast to `ℂ` to scale the matrices. No condition on `p` or `ρ` is built in. -/
noncomputable def avgState {d : Type} [Fintype d] {n : ℕ} (p : Fin n → ℝ)
    (ρ : Fin n → Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ k, (p k : ℂ) • ρ k

end OptimalSignalEnsembles
