import Mathlib
import Definitions.Def_SyncPrefix_Huffman_Automata
import Definitions.Def_ResetThreshold748_Words
import Definitions.Def_ResetThreshold748_Gaps
import Definitions.Def_ResetThreshold748_CompressionCap
open SyncPrefix.Huffman

namespace ResetThreshold748

/-- **Corollary 7.3** (Sungbin Hong, *A uniform 7/48 cubic upper bound for reset thresholds*,
hexagon:2611.00506v1, Corollary 7.3, p. 10, PDF p. 10). Interior finite estimate. Under the assumptions of Propositions 6.3 and 7.2 (`ρ < H`, `C/n ≤ 1/2`, `|v| ≤ ℓ`, the cap
`C² + U`), the automaton has a reset word of length at most `(7/48)n³ + (3/2)nU + En² + nℓ + 6n²` (equation (7.3)),
where `E = ⌈εn⌉`.

**Formalization Note.** `ε ≥ 0`; the page prints no sign. The section's assumption `1 ≤ ρ < H`, `g_ρ > n` is the hypothesis
`ρ < H`. -/
theorem corollary_7_3 {σ α : Type} [Finite σ] [Finite α] (A : σ → α → σ) (hsync : IsSynchronizing A)
    (hρ : firstLongGap A < Nat.card σ / 2) (v : List α) (ℓ : ℕ) (hv : v.length ≤ ℓ)
    (ε U : ℝ) (hε : 0 ≤ ε) (hU : 0 ≤ U) (hcap : HasCompressionCap A v ε U)
    (hc : (corank A v : ℝ) / Nat.card σ ≤ 1 / 2) :
    ∃ w : List α, IsSyncWord A w ∧
      (w.length : ℝ) ≤ 7 / 48 * (Nat.card σ : ℝ) ^ 3 + 3 / 2 * Nat.card σ * U
          + ⌈ε * Nat.card σ⌉₊ * (Nat.card σ : ℝ) ^ 2 + Nat.card σ * ℓ
          + 6 * (Nat.card σ : ℝ) ^ 2 := by sorry

end ResetThreshold748

