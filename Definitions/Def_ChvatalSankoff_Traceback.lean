import Mathlib
import Definitions.Def_TernarySync_Alphabet_EditDistance

set_option autoImplicit false

namespace ChvatalSankoff

/-- The symbol `A[i]` of a string, with the paper's 1-based index `1 ≤ i ≤ |A|` (Tomar,
hexagon:2611.00467v1, Section 2, p. 2).

**Formalization Note.** Outside `1 ≤ i ≤ |A|` the value is a default that no statement relies on. -/
def sym (A : List Bool) (i : ℕ) : Bool := A.getD (i - 1) false

/-- The table `L(i, j) = LCS(A[1..i], B[1..j])` (Section 2, p. 2). Row `0` and column `0` are `0`,
because a prefix is then empty. -/
noncomputable def lcsTable (A B : List Bool) (i j : ℕ) : ℕ :=
  TernarySync.Alphabet.lcs (A.take i) (B.take j)

/-- A table `W` on `{0, …, m} × {0, …, n}` satisfies recursion (2.1) (p. 2) with the symbols
`a_r, b_s` in place of `A[i], B[j]`: for `1 ≤ r ≤ m` and `1 ≤ s ≤ n`,
`W(r, s) = W(r-1, s-1) + 1` if `a_r = b_s`, and `max {W(r-1, s), W(r, s-1)}` otherwise. -/
def SatisfiesRecursion (m n : ℕ) (a b : ℕ → Bool) (W : ℕ → ℕ → ℤ) : Prop :=
  ∀ r s : ℕ, 1 ≤ r → r ≤ m → 1 ≤ s → s ≤ n →
    W r s = if a r = b s then W (r - 1) (s - 1) + 1 else max (W (r - 1) s) (W r (s - 1))

/-- The three moves of the canonical traceback (Section 2.2, p. 3). -/
inductive Move
  | up
  | left
  | diag

/-- The canonical traceback rule at a cell `(i, j)` with `i, j ≥ 1` of a table `W` (Section 2.2,
p. 3): up to `(i-1, j)` if `W(i-1, j) = W(i, j)`, else left to `(i, j-1)` if
`W(i, j-1) = W(i, j)`, else diagonally to `(i-1, j-1)`. The order of the two tests matters. -/
def move {R : Type*} [DecidableEq R] (W : ℕ → ℕ → R) (i j : ℕ) : Move :=
  if W (i - 1) j = W i j then Move.up
  else if W i (j - 1) = W i j then Move.left
  else Move.diag

/-- The cells at which the canonical traceback of the table `W`, started at `(i, j)` and continued
while both coordinates are at least `1`, takes a diagonal step (Section 2.2, p. 3). They are listed
from the last one visited to the first, that is, by increasing coordinates. -/
def diagonalCells {R : Type*} [DecidableEq R] (W : ℕ → ℕ → R) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | _ + 1, 0 => []
  | i + 1, j + 1 =>
    match move W (i + 1) (j + 1) with
    | Move.up => diagonalCells W i (j + 1)
    | Move.left => diagonalCells W (i + 1) j
    | Move.diag => diagonalCells W i j ++ [(i + 1, j + 1)]
  termination_by i j => i + j

/-- The diagonal cells `(i_1, j_1), …, (i_m, j_m)` of the canonical traceback of the table of
`(A, B)` started at `(|A|, |B|)`, in increasing order (Lemma 2.3, p. 3; there `|A| = |B| = n`). -/
noncomputable def diagCells (A B : List Bool) : List (ℕ × ℕ) :=
  diagonalCells (lcsTable A B) A.length B.length

/-- The cell `(i_k, j_k)` for `0 ≤ k ≤ m`, where `(i_0, j_0) = (0, 0)` (Lemma 2.3, p. 3).

**Formalization Note.** For `k > m` the value is the default `(0, 0)`, which no statement uses. -/
noncomputable def diagCell (A B : List Bool) (k : ℕ) : ℕ × ℕ :=
  ((0, 0) :: diagCells A B).getD k (0, 0)

/-- The pair `p_k = (A[i_{k-1}+1..i_k], B[j_{k-1}+1..j_k])` for `1 ≤ k ≤ m` (Lemma 2.3, p. 3). -/
noncomputable def canonicalPair (A B : List Bool) (k : ℕ) : List Bool × List Bool :=
  ((A.take (diagCell A B k).1).drop (diagCell A B (k - 1)).1,
   (B.take (diagCell A B k).2).drop (diagCell A B (k - 1)).2)

/-- The canonical decomposition `p_1, …, p_m` of `(A, B)` (Section 2.2, p. 3), where `m` is the
number of diagonal steps. It is empty when `m = 0`. -/
noncomputable def canonicalDecomposition (A B : List Bool) : List (List Bool × List Bool) :=
  (List.range (diagCells A B).length).map (fun k => canonicalPair A B (k + 1))

end ChvatalSankoff
