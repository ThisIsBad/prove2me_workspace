import Mathlib

namespace WassChanceCvx

/-- **The normalized slack `f(x, ζ)`.**
Shen, Jiang, arXiv:2111.02486v2, p.7: "we define function `f : ℝⁿ × ℝ^m → ℝ`,
`f(x, ζ) := min_{i∈[m]∖I(x)} {(bᵢ(x) − aᵢ(x)ᵀζ)/‖aᵢ(x)‖_*}`, where `I(x) := {i ∈ [m] : aᵢ(x) = 0}`."

`slack a β ζ = min_{i : aᵢ ≠ 0} (βᵢ − aᵢ(ζ)) / ‖aᵢ‖_*`; with `a = A(x)`, `β = b(x)` it is
`f(x, ζ)`.

**Formalization Note.** `‖aᵢ‖_*` is the operator norm of the functional `aᵢ`, i.e. the dual norm
of the norm of `E`. The minimum is the real infimum over the finite index set `[m] ∖ I(x)`; it is
the paper's minimum when some row is nonzero (`A(x) ≠ 0`). When all rows vanish the paper's `f`
is undefined and the value is Lean's junk `0`; every statement using `slack` assumes `A(x) ≠ 0`. -/
noncomputable def slack {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (a : Fin k → StrongDual ℝ E) (β : Fin k → ℝ) (ζ : E) : ℝ :=
  ⨅ i : {i : Fin k // a i ≠ 0}, (β i - a i ζ) / ‖a i‖

end WassChanceCvx
