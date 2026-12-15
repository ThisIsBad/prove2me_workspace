import Mathlib

namespace LeastMajorized

/-- **The set function of a set `C`**, Schoot Uiterkamp, arXiv:2201.06596v2, Lemma 15, p.16 and
Theorem 5, p.18: `f(A) := max_{x∈C} x(A)` for `A ∈ 2^N`, where `x(A) = Σ_{i∈A} xᵢ`.

**Formalization Note** The maximum is `sSup` of the real set `{x(A) | x ∈ C}`. For a nonempty
compact `C` (Theorem 5) or a nonempty closed bounded `C` (Lemma 15, whose hypothesis forces
`C ≠ ∅`), this set is nonempty, compact and its supremum is attained, so `sSup` is the paper's
maximum. For `C = ∅` the value is Lean's junk `sSup ∅ = 0`; the paper's max is undefined there,
and every statement of the mission is false or vacuous for `C = ∅` independently of this value
(see the mission's notes). -/
noncomputable def maxSetFn {n : ℕ} (C : Set (Fin n → ℝ)) (A : Finset (Fin n)) : ℝ :=
  sSup ((fun x : Fin n → ℝ => ∑ i ∈ A, x i) '' C)

end LeastMajorized
