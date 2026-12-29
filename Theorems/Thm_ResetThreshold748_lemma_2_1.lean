import Mathlib
import Definitions.Def_SyncPrefix_Huffman_Automata
import Definitions.Def_ResetThreshold748_Words
open SyncPrefix.Huffman

namespace ResetThreshold748

/-- **Lemma 2.1** (Sungbin Hong, *A uniform 7/48 cubic upper bound for reset thresholds*,
hexagon:2611.00506v1, Lemma 2.1, p. 3, PDF p. 3). Pin–Frankl compression. In a synchronizing automaton with `n` states:
(1) every `T` with `|T| = s ≥ 2` is compressed by a word of length at most `C(n − s + 2, 2)`;
(2) a word of corank `r ≤ n − 2` extends to a word of larger corank with at most `PF(r) = C(r + 2, 2)` more letters;
(3) a word of corank at least `C` extends to a reset word with at most `∑_{r=C}^{n−2} PF(r)` more letters;
(4) that sum equals `C(n + 1, 3) − C(C + 2, 3)` and is at most `(n³ − C³)/6` (equation (2.1)).

**Formalization Note.** `r ≤ n − 2` is written `r + 2 ≤ n`, and `r = C, …, n − 2` is `Finset.Ico C (n − 1)`. Part (4) is stated
for `0 ≤ C ≤ n − 1`, the possible coranks. The classical sources are Pin and Frankl. -/
theorem lemma_2_1 {σ α : Type} [Finite σ] [Finite α] (A : σ → α → σ) (hsync : IsSynchronizing A) :
    (∀ T : Set σ, 2 ≤ T.ncard →
      ∃ w : List α, w.length ≤ (Nat.card σ - T.ncard + 2).choose 2 ∧ Compresses A w T) ∧
    (∀ u : List α, corank A u + 2 ≤ Nat.card σ →
      ∃ z : List α, z.length ≤ (corank A u + 2).choose 2 ∧ corank A u < corank A (u ++ z)) ∧
    (∀ (u : List α) (C : ℕ), C ≤ corank A u →
      ∃ z : List α, z.length ≤ ∑ r ∈ Finset.Ico C (Nat.card σ - 1), (r + 2).choose 2 ∧
        IsSyncWord A (u ++ z)) ∧
    (∀ C : ℕ, C < Nat.card σ →
      ((∑ r ∈ Finset.Ico C (Nat.card σ - 1), (r + 2).choose 2 : ℕ) : ℝ)
          = ((Nat.card σ + 1).choose 3 : ℝ) - ((C + 2).choose 3 : ℝ) ∧
      ((Nat.card σ + 1).choose 3 : ℝ) - ((C + 2).choose 3 : ℝ)
          ≤ ((Nat.card σ : ℝ) ^ 3 - (C : ℝ) ^ 3) / 6) := by sorry

end ResetThreshold748

