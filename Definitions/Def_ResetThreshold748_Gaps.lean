import Mathlib
import Definitions.Def_SyncPrefix_Huffman_Automata
import Definitions.Def_ResetThreshold748_Words

namespace ResetThreshold748

/-! Minimum corank lengths `λ_i`, their gaps `g_i`, and the first long gap `ρ`
(Sungbin Hong, *A uniform 7/48 cubic upper bound for reset thresholds*, hexagon:2611.00506v1, Section 6, p. 7). Throughout `n = Nat.card σ` and `H = ⌊n/2⌋`. -/

variable {σ α : Type}

/-- `λ_i`: the minimum length of a word of corank at least `i` (p. 7).

**Formalization Note.** The paper defines it for `0 ≤ i ≤ n − 1`, where a synchronizing automaton has such
words. For larger `i` the set is empty and the value is `0`; no statement uses it. The empty word gives
`λ_0 = 0`. -/
noncomputable def minCorankLength (A : σ → α → σ) (i : ℕ) : ℕ :=
  sInf {L | ∃ w : List α, w.length = L ∧ i ≤ corank A w}

/-- `g_i = λ_{i+1} − λ_i` (p. 7). For `i + 1 ≤ n − 1` and a synchronizing automaton the subtraction does not
truncate, since `λ` is nondecreasing there. -/
noncomputable def gap (A : σ → α → σ) (i : ℕ) : ℕ := minCorankLength A (i + 1) - minCorankLength A i

/-- `ρ`: the least index `i < H = ⌊n/2⌋` with `g_i > n` if one exists, and `H` otherwise (p. 7). -/
noncomputable def firstLongGap (A : σ → α → σ) : ℕ :=
  sInf ({i | i < Nat.card σ / 2 ∧ Nat.card σ < gap A i} ∪ {Nat.card σ / 2})

end ResetThreshold748
