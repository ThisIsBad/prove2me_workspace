import Mathlib
import Definitions.Def_LosslessQLTC_Greedy

namespace LosslessQLTC

/-- Lemma 5.4 (arXiv:2610.00525, held version, sha256 d61f0ed9…, p.41): for an input cochain `f`,
Algorithm 1 stops after at most `D_{[k]} · ∥f∥` iterations and returns a locally-minimal cochain.

**Formalization Note.** The algorithm is nondeterministic, so the bound is for every run. The second
clause says a run that stops exists (which also follows from the first, as the norm decreases), and
the third that any state from which no iteration is available is locally minimal. The input level
is `i = q + 1`, so `1 ≤ i ≤ k` is `q + 1 ≤ k`. -/
theorem lemma_5_4 {k : ℕ} (X : SquareComplex k) (q : ℕ) (hq : q + 1 ≤ k)
    (f : Level X (q + 1) → ZMod 2) :
    (∀ (n : ℕ) (g : Level X (q + 1) → ZMod 2), GreedyRun X q n f g →
      (n : ℝ) ≤ (prodD X.D Finset.univ : ℝ) * normC X f) ∧
    (∃ (n : ℕ) (g : Level X (q + 1) → ZMod 2), GreedyRun X q n f g ∧
      ∀ g', ¬ GreedyStep X q g g') ∧
    (∀ g : Level X (q + 1) → ZMod 2, (∀ g', ¬ GreedyStep X q g g') →
      IsLocallyMinimal X (q + 1) g) := by sorry

end LosslessQLTC

