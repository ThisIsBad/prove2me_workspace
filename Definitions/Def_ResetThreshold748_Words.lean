import Mathlib
import Definitions.Def_SyncPrefix_Huffman_Automata
open SyncPrefix.Huffman

namespace ResetThreshold748

/-! Images, rank, corank and compression (Sungbin Hong, *A uniform 7/48 cubic upper bound for reset thresholds*, hexagon:2611.00506v1, Section 2, p. 3).

**Formalization Note.** A complete deterministic automaton with state type `σ` and alphabet `α` is its
transition function `A : σ → α → σ`; words are lists of letters acting on the right through the published
`SyncPrefix.Huffman.run`, so `run A q (u ++ v) = run A (run A q u) v`. The number of states is `Nat.card σ`,
and cardinalities of sets of states are `Set.ncard`; every theorem assumes `σ` finite, where both are the
usual cardinality. -/

variable {σ α : Type}

/-- `T · w = {q · w : q ∈ T}` (p. 3). -/
def image (A : σ → α → σ) (T : Set σ) (w : List α) : Set σ := (fun q => run A q w) '' T

/-- The rank `rk(w) = |Q · w|` (p. 3). -/
noncomputable def rank (A : σ → α → σ) (w : List α) : ℕ := (image A Set.univ w).ncard

/-- The corank `n − rk(w)` (p. 3). The subtraction never truncates for finite `σ`, since `rk(w) ≤ n`. -/
noncomputable def corank (A : σ → α → σ) (w : List α) : ℕ := Nat.card σ - rank A w

/-- The word `w` compresses `T` if `|T · w| < |T|` (p. 3). -/
def Compresses (A : σ → α → σ) (w : List α) (T : Set σ) : Prop := (image A T w).ncard < T.ncard

end ResetThreshold748
