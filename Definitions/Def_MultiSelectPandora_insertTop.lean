import Mathlib

namespace MultiSelectPandora

/-- **Keeping the top `k` after inserting a value**: `top_k(α ∪ {x}) = sort(α_1, …, α_{k−1}, max{α_k, x})`.
Beyhaghi–Han–Luqman manuscript, §2.2, p.6 (PDF p.7), and Table 1, p.7 (PDF p.8).

**Formalization Note.** On a sorted `α` the `j`-th entry of the result is `max(α_j, min(x, α_{j−1}))`, with `α_0 = +∞`. The
verification file proves that this is the sorted rearrangement of `(α_1, …, α_{k−1}, max{α_k, x})`. A negative `x` leaves
`α` unchanged, which matches the `k` zeros of `top_k`. -/
noncomputable def insertTop {k : ℕ} (α : Fin k → ℝ) (x : ℝ) : Fin k → ℝ := fun j =>
  if h : j.val = 0 then max (α j) x else max (α j) (min x (α ⟨j.val - 1, by omega⟩))

end MultiSelectPandora
