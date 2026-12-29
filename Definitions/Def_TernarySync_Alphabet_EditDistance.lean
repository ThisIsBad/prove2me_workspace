import Mathlib

set_option autoImplicit false

namespace TernarySync.Alphabet

/-- One edit step of the insertion–deletion channel (Xu, Fu, Qiao, Tao, §2.1, p. 13): `y` arises
from `x` by inserting one symbol (`x = u v`, `y = u a v`) or by deleting one symbol
(`x = u a v`, `y = u v`). Substitutions are not edit steps. -/
def IDStep {α : Type*} (x y : List α) : Prop :=
  (∃ u v : List α, ∃ a : α, x = u ++ v ∧ y = u ++ a :: v) ∨
    (∃ u v : List α, ∃ a : α, x = u ++ a :: v ∧ y = u ++ v)

/-- `IDScript n x y`: the word `x` is transformed into `y` by a chain of exactly `n` single-symbol
insertions and deletions. -/
inductive IDScript {α : Type*} : ℕ → List α → List α → Prop
  | refl (x : List α) : IDScript 0 x x
  | step {n : ℕ} {x y z : List α} : IDStep x y → IDScript n y z → IDScript (n + 1) x z

/-- The insertion–deletion distance `ED(x, y)`: the minimum number of symbol insertions and
deletions transforming `x` into `y` (§2.1, p. 13). The set of script lengths is never empty
(delete every symbol of `x`, then insert every symbol of `y`), so the infimum is a minimum. -/
noncomputable def ed {α : Type*} (x y : List α) : ℕ :=
  sInf {n : ℕ | IDScript n x y}

/-- The longest common subsequence length `LCS(x, y)`: the largest length of a word that is a
(not necessarily contiguous) subsequence of both `x` and `y` (§2.1, p. 13). The set of such
lengths contains `0` and is bounded by the length of `x`, so the supremum is a maximum. -/
noncomputable def lcs {α : Type*} (x y : List α) : ℕ :=
  sSup {k : ℕ | ∃ z : List α, z.Sublist x ∧ z.Sublist y ∧ z.length = k}

/-- The factor `S[i, j)` in 0-based indexing: the symbols of `S` at positions `i, …, j − 1`.
The paper's 1-based factor `S[i, j) = S_i ⋯ S_{j−1}` (`1 ≤ i ≤ j ≤ n + 1`) is
`factor S (i − 1) (j − 1)`. -/
def factor {α : Type*} (S : List α) (i j : ℕ) : List α :=
  (S.drop i).take (j - i)

end TernarySync.Alphabet
