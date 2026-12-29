import Mathlib

set_option autoImplicit false

namespace ChvatalSankoff

/-- A pair of nonempty strings `(u, w)` is a minimal match pair if `u[|u|] = w[|w|]` and
`u[i] ≠ w[j]` for every other pair of positions `(i, j)` (Tomar, hexagon:2611.00467v1,
Section 2.1, p. 3).

**Formalization Note.** Positions are 0-based here: `(i, j)` with `i < |u|`, `j < |w|` is the
paper's `(i+1, j+1)`, and the last positions are `i + 1 = |u|`, `j + 1 = |w|`. -/
def IsMinimalMatchPair (p : List Bool × List Bool) : Prop :=
  p.1 ≠ [] ∧ p.2 ≠ [] ∧ p.1.getLast? = p.2.getLast? ∧
    ∀ (i j : ℕ) (hi : i < p.1.length) (hj : j < p.2.length),
      ¬(i + 1 = p.1.length ∧ j + 1 = p.2.length) → p.1[i] ≠ p.2[j]

/-- The pair `T_{c,l}` for `c ∈ Σ`, `l ∈ ℤ` (Section 2.1, p. 3), where `c̄ = 1 - c`:
`T_{c,l} = (c̄^l c, c)` if `l ≥ 0` and `T_{c,l} = (c, c̄^{|l|} c)` if `l < 0`. Its size (total
length) is `|l| + 2`. -/
def matchPair (c : Bool) (l : ℤ) : List Bool × List Bool :=
  if 0 ≤ l then (List.replicate l.natAbs (!c) ++ [c], [c])
  else ([c], List.replicate l.natAbs (!c) ++ [c])

/-- The truncated index `l' = sign(l) · min {|l|, h - 1}` (Section 3, p. 4). -/
def truncIndex (h : ℕ) (l : ℤ) : ℤ := l.sign * min |l| ((h : ℤ) - 1)

/-- The truncation `µ(T_{c,l}) = T_{c,l'}`, `l' = sign(l) min {|l|, h - 1}`, of a minimal match pair
to an input of `M_h` (Section 3, p. 4).

**Formalization Note.** The paper defines `µ` on the pairs `T_{c,l}`. The index is recovered from
the pair `(u, w)` as `c =` last symbol of `u` and `l = |u| - |w|`; the lemma `truncate_matchPair`
below checks that this is the paper's `µ` on every `T_{c,l}`. On pairs that are not minimal match
pairs the value is irrelevant. -/
def truncate (h : ℕ) (p : List Bool × List Bool) : List Bool × List Bool :=
  matchPair (p.1.getLast?.getD false) (truncIndex h ((p.1.length : ℤ) - (p.2.length : ℤ)))

/-- `µ(T_{c,l}) = T_{c,l'}` with `l' = sign(l) min {|l|, h - 1}`. -/
theorem truncate_matchPair (h : ℕ) (c : Bool) (l : ℤ) :
    truncate h (matchPair c l) = matchPair c (truncIndex h l) := by
  unfold truncate
  have key : ((matchPair c l).1.length : ℤ) - ((matchPair c l).2.length : ℤ) = l := by
    unfold matchPair
    split_ifs with h0
    · simp [abs_of_nonneg h0]
    · simp [abs_of_neg (not_le.mp h0)]
  have key2 : (matchPair c l).1.getLast?.getD false = c := by
    unfold matchPair; split_ifs <;> simp
  rw [key, key2]

end ChvatalSankoff
