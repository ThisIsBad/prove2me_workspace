import Mathlib

namespace WassChanceCvx

/-- **The safe event `𝒮(x) = {ξ : A(x)ξ ≤ b(x)}`.**
Shen, Jiang, arXiv:2111.02486v2, Notation, p.4: "For a given decision `x`, we denote by `𝒮(x)` the
event `{ξ : A(x)ξ ≤ b(x)}` and by `𝒮ᶜ(x)` its complement."

`safeSet a β` is `{ξ ∈ E : aᵢ(ξ) ≤ βᵢ for every row i}`, for rows `a : Fin k → StrongDual ℝ E`
and right-hand side `β : Fin k → ℝ`. With `a = A(x)` and `β = b(x)` it is `𝒮(x)`.

**Formalization Note.** `ℝ^q` with an arbitrary norm is a finite-dimensional real normed space
`E`; row `i` of `A(x)`, `aᵢ(x)ᵀ`, is the continuous linear functional `a i` on `E`. With no rows
(`k = 0`) the safe set is all of `E`. -/
def safeSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (a : Fin k → StrongDual ℝ E) (β : Fin k → ℝ) : Set E :=
  {ξ | ∀ i, a i ξ ≤ β i}

end WassChanceCvx
