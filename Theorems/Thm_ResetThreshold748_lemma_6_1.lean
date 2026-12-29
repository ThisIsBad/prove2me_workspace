import Mathlib
import Definitions.Def_SyncPrefix_Huffman_Automata
import Definitions.Def_ResetThreshold748_Words
import Definitions.Def_ResetThreshold748_Gaps
open SyncPrefix.Huffman

namespace ResetThreshold748

/-- **Lemma 6.1** (Sungbin Hong, *A uniform 7/48 cubic upper bound for reset thresholds*,
hexagon:2611.00506v1, Lemma 6.1, p. 8, PDF p. 8). Gap upgrade. Let `ρ < H = ⌊n/2⌋`. For `ρ ≤ r < H`, a word `u` of corank `r` admits an upgrade, that is, a word of
larger corank, of extra cost at most `2r + ∑_{0 ≤ j < ρ, i_j ≤ r} 2 i_j` with `i_j = ⌈g_j/2⌉` (equation (6.2)).

**Formalization Note.** `⌈g/2⌉` is `(g + 1)/2` in natural-number division. The new word need not extend `u`. The section's
assumption `1 ≤ ρ < H`, `g_ρ > n` is the hypothesis `ρ < H`, which implies the rest for a synchronizing automaton. -/
theorem lemma_6_1 {σ α : Type} [Finite σ] [Finite α] (A : σ → α → σ) (hsync : IsSynchronizing A)
    (hρ : firstLongGap A < Nat.card σ / 2) (u : List α)
    (hr : firstLongGap A ≤ corank A u) (hrH : corank A u < Nat.card σ / 2) :
    ∃ w : List α, corank A u < corank A w ∧
      w.length ≤ u.length + (2 * corank A u +
        ∑ j ∈ (Finset.range (firstLongGap A)).filter (fun j => (gap A j + 1) / 2 ≤ corank A u),
          2 * ((gap A j + 1) / 2)) := by sorry

end ResetThreshold748

