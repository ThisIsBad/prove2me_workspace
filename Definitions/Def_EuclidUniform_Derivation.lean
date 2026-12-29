import Mathlib

namespace EuclidUniform

/-!
# Remainder derivations and the derivation length G(a, b)

Davies, *The Euclidean algorithm is not optimal among uniform processes*, hexagon:2610.00604v1,
Section 1 ("Derivations"), p. 1.

**Formalization Note.**
* A derivation is the whole list, inputs included. Its number of instructions is its length
  minus 2; the definition of `G` writes this as `l.length = n + 2`, so there is no truncated
  subtraction.
* The operands of an instruction are earlier entries, and the divisor is positive (Lean's
  `x % 0 = x` is never used). No constant is supplied, not even 0 or 1.
* `G a b` is a genuine minimum: `exists_derivation_gcd` proves that some derivation contains
  `gcd(a, b)` for every pair of natural numbers, `(0, 0)` included, and `G` is `Nat.find` of it.
-/

/-- A derivation from `a, b` (p. 1): a finite list that starts with `a, b` and in which each
further entry is `rem(x, y)` for earlier entries `x, y` with `y > 0`. -/
inductive IsDerivation (a b : ℕ) : List ℕ → Prop
  | inputs : IsDerivation a b [a, b]
  | instruction {l : List ℕ} {x y : ℕ} (hl : IsDerivation a b l) (hx : x ∈ l) (hy : y ∈ l)
      (hpos : 0 < y) : IsDerivation a b (l ++ [x % y])

/-- A derivation has at least its two inputs as entries. -/
theorem IsDerivation.two_le_length {a b : ℕ} {l : List ℕ} (h : IsDerivation a b l) :
    2 ≤ l.length := by
  induction h with
  | inputs => simp
  | instruction _ _ _ _ ih => simp only [List.length_append, List.length_singleton]; omega

/-- Euclid's algorithm continues any derivation containing `x, y` to one containing
`gcd(x, y)`. -/
theorem IsDerivation.exists_gcd {a b : ℕ} :
    ∀ (y x : ℕ) (l : List ℕ), IsDerivation a b l → x ∈ l → y ∈ l →
      ∃ l', IsDerivation a b l' ∧ Nat.gcd x y ∈ l' := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro x l hl hx hy
    rcases Nat.eq_zero_or_pos y with h0 | hpos
    · subst h0
      exact ⟨l, hl, by simpa using hx⟩
    · obtain ⟨l', hl', hg⟩ := ih (x % y) (Nat.mod_lt x hpos) y (l ++ [x % y])
        (hl.instruction hx hy hpos) (by simp [hy]) (by simp)
      refine ⟨l', hl', ?_⟩
      rwa [Nat.gcd_comm x y, Nat.gcd_rec y x, Nat.gcd_comm (x % y) y]

/-- Some derivation from `a, b` contains `gcd(a, b)`; the minimum defining `G` exists. -/
theorem exists_derivation_gcd (a b : ℕ) :
    ∃ n : ℕ, ∃ l : List ℕ, IsDerivation a b l ∧ l.length = n + 2 ∧ Nat.gcd a b ∈ l := by
  obtain ⟨l, hl, hg⟩ :=
    IsDerivation.exists_gcd b a [a, b] (IsDerivation.inputs (a := a) (b := b)) (by simp) (by simp)
  exact ⟨l.length - 2, l, hl, by have := hl.two_le_length; omega, hg⟩

open Classical in
/-- `G(a, b)` (p. 1): the least number of instructions in a derivation from `a, b` containing
`gcd(a, b)`. -/
noncomputable def G (a b : ℕ) : ℕ := Nat.find (exists_derivation_gcd a b)

end EuclidUniform
