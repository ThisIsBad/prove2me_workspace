import Mathlib

namespace SpedalieriQHT

/-- The fidelity `F(|ψ⟩, ρ) = ⟨ψ|ρ|ψ⟩` between a pure state `|ψ⟩` and an operator `ρ`.

Spedalieri–Braunstein, arXiv:1407.0884v3, Sec. III, Eq. (17), p.3 ("F is the fidelity between
|ψ0⟩ and ρ1"), and Eq. (21), p.3 (`F(|ψ0⟩, |ψ1⟩) = |⟨ψ0|ψ1⟩|²`).

**Formalization Note.** The paper follows the convention of its Ref. [19] (squared fidelity),
as (21) shows: for a pure state and a density operator this is `⟨ψ|ρ|ψ⟩`. Lean takes the real
part of `⟪ψ, ρ ψ⟫_ℂ`, which is real for self-adjoint `ρ`. -/
noncomputable def pureFidelity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ : H) (ρ : H →L[ℂ] H) : ℝ :=
  (inner ℂ ψ (ρ ψ)).re

end SpedalieriQHT
