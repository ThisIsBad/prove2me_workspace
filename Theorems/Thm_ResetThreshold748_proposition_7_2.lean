import Mathlib
import Definitions.Def_SyncPrefix_Huffman_Automata
import Definitions.Def_ResetThreshold748_Words
import Definitions.Def_ResetThreshold748_Scalars
import Definitions.Def_ResetThreshold748_CompressionCap
open SyncPrefix.Huffman

namespace ResetThreshold748

/-- **Proposition 7.2** (Sungbin Hong, *A uniform 7/48 cubic upper bound for reset thresholds*,
hexagon:2611.00506v1, Proposition 7.2, p. 10, PDF p. 10). Mixed completion. Under the cap assumptions of Proposition 6.3, assume `0 ≤ c = C/n ≤ 1/2`. From any word `u` of
corank at least `H = ⌊n/2⌋` one can reach rank one with a word `w` satisfying
`|w| ≤ |u| + (7/48 − S(c))n³ + nU + En²/2 + 3n²` (equation (7.2)), where `E = ⌈εn⌉`.

**Formalization Note.** `w` need not extend `u`. The assumption on `ρ` from Section 6 and the length bound `ℓ` for `v` do not
occur in the conclusion and are not assumed. `ε ≥ 0`; the page prints no sign. -/
theorem proposition_7_2 {σ α : Type} [Finite σ] [Finite α] (A : σ → α → σ) (hsync : IsSynchronizing A)
    (v : List α) (ε U : ℝ) (hε : 0 ≤ ε) (hU : 0 ≤ U) (hcap : HasCompressionCap A v ε U)
    (hc : (corank A v : ℝ) / Nat.card σ ≤ 1 / 2)
    (u : List α) (hu : Nat.card σ / 2 ≤ corank A u) :
    ∃ w : List α, IsSyncWord A w ∧
      (w.length : ℝ) ≤ u.length
          + (7 / 48 - completionSaving ((corank A v : ℝ) / Nat.card σ)) * (Nat.card σ : ℝ) ^ 3
          + Nat.card σ * U + ⌈ε * Nat.card σ⌉₊ * (Nat.card σ : ℝ) ^ 2 / 2
          + 3 * (Nat.card σ : ℝ) ^ 2 := by sorry

end ResetThreshold748

