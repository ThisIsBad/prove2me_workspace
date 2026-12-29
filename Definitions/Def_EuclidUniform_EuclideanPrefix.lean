import Mathlib

namespace EuclidUniform

/-- A Euclidean prefix `r₀ = a > r₁ = b > ⋯ > r_h > 0` with `r_{i-1} = q_i r_i + r_{i+1}` and
`q_i ≥ 1` for `1 ≤ i < h` (Davies, hexagon:2610.00604v1, Lemma 3, p. 3).

**Formalization Note.** `r : ℕ → ℕ` is a sequence of which only the entries `r 0, …, r h` are
constrained. The recurrence is written with the index shifted by one (`i + 1` for the paper's
`i`), so no truncated subtraction occurs. `1 ≤ h` because the prefix displays both `r₀` and `r₁`.
The strict decrease and the recurrence make `r_{i+1}` the remainder of `r_{i-1}` by `r_i`. -/
structure IsEuclideanPrefix (a b h : ℕ) (r : ℕ → ℕ) : Prop where
  one_le : 1 ≤ h
  first : r 0 = a
  second : r 1 = b
  decreasing : ∀ i < h, r (i + 1) < r i
  last_pos : 0 < r h
  recurrence : ∀ i, i + 1 < h → ∃ q : ℕ, 1 ≤ q ∧ r i = q * r (i + 1) + r (i + 2)

end EuclidUniform
