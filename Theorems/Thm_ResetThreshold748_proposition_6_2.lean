import Mathlib
import Definitions.Def_SyncPrefix_Huffman_Automata
import Definitions.Def_ResetThreshold748_Words
import Definitions.Def_ResetThreshold748_Gaps
import Definitions.Def_ResetThreshold748_Scalars
open SyncPrefix.Huffman

namespace ResetThreshold748

/-- **Proposition 6.2** (Sungbin Hong, *A uniform 7/48 cubic upper bound for reset thresholds*,
hexagon:2611.00506v1, Proposition 6.2, p. 8, PDF p. 8). Cheap-gap prefix. Let `ρ < H = ⌊n/2⌋`. If a word `v` has corank `C` and length at most `ℓ`, some word has corank at
least `H` and length at most `2(ρ − C)₊ n² W(ρ/n) + nℓ + 3n²` (equation (6.3)).

**Formalization Note.** `(ρ − C)₊` is the real number `max (ρ − C) 0`. The leading term is a product of `2(ρ − C)₊`, `n²` and
`W(ρ/n)`. The section's assumption `1 ≤ ρ < H`, `g_ρ > n` is the hypothesis `ρ < H`. -/
theorem proposition_6_2 {σ α : Type} [Finite σ] [Finite α] (A : σ → α → σ) (hsync : IsSynchronizing A)
    (hρ : firstLongGap A < Nat.card σ / 2) (v : List α) (ℓ : ℕ) (hv : v.length ≤ ℓ) :
    ∃ w : List α, Nat.card σ / 2 ≤ corank A w ∧
      (w.length : ℝ) ≤ 2 * max ((firstLongGap A : ℝ) - corank A v) 0 * (Nat.card σ : ℝ) ^ 2
          * gapWeight ((firstLongGap A : ℝ) / Nat.card σ)
        + Nat.card σ * ℓ + 3 * (Nat.card σ : ℝ) ^ 2 := by sorry

end ResetThreshold748

