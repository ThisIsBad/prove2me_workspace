import Mathlib
import Definitions.Def_SyncPrefix_Huffman_Automata
import Definitions.Def_ResetThreshold748_Words
import Definitions.Def_ResetThreshold748_Gaps
import Definitions.Def_ResetThreshold748_Scalars
import Definitions.Def_ResetThreshold748_CompressionCap
open SyncPrefix.Huffman

namespace ResetThreshold748

/-- **Proposition 6.3** (Sungbin Hong, *A uniform 7/48 cubic upper bound for reset thresholds*,
hexagon:2611.00506v1, Proposition 6.3, p. 8, PDF p. 8). Combined prefix. Let `ρ < H = ⌊n/2⌋`. Suppose the word `v` has corank `C`, length at most `ℓ`, and supplies the
compression cap `C² + U`, `U ≥ 0`, for every set of size at least two and at least `(n − C)/2 + εn`. With `c = C/n`,
`x = ρ/n` and `E = ⌈εn⌉`, some word `u` of corank at least `H` satisfies
`|u| ≤ p(c, x)n³ + nU/2 + En²/2 + nℓ + 3n²` (equation (6.5)).

**Formalization Note.** `ε ≥ 0`; the page prints no sign. The section's assumption `1 ≤ ρ < H`, `g_ρ > n` is the hypothesis
`ρ < H`. -/
theorem proposition_6_3 {σ α : Type} [Finite σ] [Finite α] (A : σ → α → σ) (hsync : IsSynchronizing A)
    (hρ : firstLongGap A < Nat.card σ / 2) (v : List α) (ℓ : ℕ) (hv : v.length ≤ ℓ)
    (ε U : ℝ) (hε : 0 ≤ ε) (hU : 0 ≤ U) (hcap : HasCompressionCap A v ε U) :
    ∃ u : List α, Nat.card σ / 2 ≤ corank A u ∧
      (u.length : ℝ) ≤
        prefixCost ((corank A v : ℝ) / Nat.card σ) ((firstLongGap A : ℝ) / Nat.card σ)
            * (Nat.card σ : ℝ) ^ 3
          + Nat.card σ * U / 2 + ⌈ε * Nat.card σ⌉₊ * (Nat.card σ : ℝ) ^ 2 / 2
          + Nat.card σ * ℓ + 3 * (Nat.card σ : ℝ) ^ 2 := by sorry

end ResetThreshold748

