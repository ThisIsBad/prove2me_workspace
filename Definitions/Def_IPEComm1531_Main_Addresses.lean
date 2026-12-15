import Mathlib
import Definitions.Def_IPEComm1531_Main_Basic

set_option autoImplicit false

namespace IPEComm1531.Main

/-- Appendix C, proof of Lemma 3.4, step 1: scan `{0,1}^{8d}` in lexicographic order and retain
a string when its distance from every previously retained string is at least `2d`, stopping after
`2^d` strings. -/
def addressStrings (d : ℕ) : List (Bits (8 * d)) :=
  (List.range (2 ^ (8 * d))).foldl (fun kept k =>
    let v := bitsOfNat (8 * d) k
    if kept.length < 2 ^ d ∧ ∀ w ∈ kept, 2 * d ≤ distance w v
    then kept ++ [v] else kept) []

/-- Appendix C, step 2: `w_σ` repeats the `σ`-th retained string (in lexicographic order of `σ`)
exactly `⌊r/(8d)⌋` times and pads with zeros to length `r`. -/
def address (r d : ℕ) (s : Bits d) : Bits r :=
  fun i => if h : i.val < 8 * d * (r / (8 * d)) then
    ((addressStrings d)[bitsNat s]?.getD 0) ⟨i.val % (8 * d), by
      have : 0 < 8 * d := by
        rcases Nat.eq_zero_or_pos (8 * d) with h0 | h0
        · rw [h0] at h; simp at h
        · exact h0
      exact Nat.mod_lt _ this⟩
  else 0

end IPEComm1531.Main
