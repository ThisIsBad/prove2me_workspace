import Mathlib
import Definitions.Def_AHU_Hierarchy_ERegex

/-!
Lemma 11.1 — Aho, Hopcroft & Ullman, *The Design and Analysis of Computer Algorithms* (1974),
p. 411.

"For every `k ≥ 1`, there exists a yardstick of length greater than `2^k` which can be denoted by
a semiextended regular expression `R` such that `|R| ≤ ck²` for some constant `c` independent of
`k`."

The constant `c` is quantified before `k`.  The alphabet may depend on `k` (the book's proof uses
`k + 1` symbols `a₀, …, a_k`, with `a_k` as the marker `#`); it is a finite type.  A semiextended
expression has no complement, so its denotation does not depend on the alphabet (`Set.univ`).
-/

namespace AHU.Hierarchy

/-- **Lemma 11.1** (p. 411). -/
theorem lemma_11_1 :
    ∃ c : ℕ, ∀ k : ℕ, 1 ≤ k →
      ∃ (α : Type) (_ : Fintype α) (Y : Set (List α)) (m : ℕ),
        IsYardstick Y m ∧ 2 ^ k < m ∧
        ∃ R : ERegex α, R.IsSemiextended ∧ R.denote Set.univ = Y ∧ R.size ≤ c * k ^ 2 := by sorry

end AHU.Hierarchy

