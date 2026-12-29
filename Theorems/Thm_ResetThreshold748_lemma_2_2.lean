import Mathlib
import Definitions.Def_SyncPrefix_Huffman_Automata
import Definitions.Def_ResetThreshold748_Words
open SyncPrefix.Huffman

namespace ResetThreshold748

/-- **Lemma 2.2** (Sungbin Hong, *A uniform 7/48 cubic upper bound for reset thresholds*,
hexagon:2611.00506v1, Lemma 2.2, p. 4, PDF p. 4). Avoid-or-compress and stable-rank upgrade.
(1) If `∅ ≠ P ⊊ T` and some word `z` satisfies `P ⊄ T · z`, then some word `w` with `|w| ≤ n − |P|` satisfies
`P ⊄ T · w` or compresses `T`.
(2) In a synchronizing automaton, if `u` has corank `r ≥ 1`, `2(r + 1) ≤ n`, and `rk(v) ≤ rk(w)` whenever
`|w| ≤ |v| + 2r` (equation (2.2)), then some word has corank at least `r + 1` and length at most `|u| + |v| + 2r`.

**Formalization Note.** Correction: the printed second assertion does not assume that the automaton is synchronizing, and it is
false without that hypothesis. On the states `0, 1, 2, 3` with one letter `a` sending `1` to `0` and fixing the other states,
`u = v = a` has corank `1` and satisfies (2.2), but no word has corank `2`. The proof on p. 4 uses synchronization
("synchronization permits eventual avoidance"), so (2) assumes it. Assertion (1) is stated for every complete automaton, as
printed. The new word in (2) need not extend `u` or `v`. The classical sources are Szykuła (part 1) and Shitov (part 2). -/
theorem lemma_2_2 {σ α : Type} [Finite σ] [Finite α] (A : σ → α → σ) :
    (∀ P T : Set σ, P.Nonempty → P ⊂ T → (∃ z : List α, ¬ P ⊆ image A T z) →
      ∃ w : List α, w.length ≤ Nat.card σ - P.ncard ∧
        (¬ P ⊆ image A T w ∨ Compresses A w T)) ∧
    (IsSynchronizing A → ∀ u v : List α, 1 ≤ corank A u →
      2 * (corank A u + 1) ≤ Nat.card σ →
      (∀ w : List α, w.length ≤ v.length + 2 * corank A u → rank A v ≤ rank A w) →
      ∃ w : List α, corank A u + 1 ≤ corank A w ∧
        w.length ≤ u.length + v.length + 2 * corank A u) := by sorry

end ResetThreshold748

