import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_Influence
import Definitions.Def_QCopyMono_PathExperiment

namespace QCopyMono

open QAlgorithms

/-- Naik, *Quantum Copy Complexity of Testing Monotonicity and Other Properties*, STOC 2027
submission (manuscript sha256 10fb4175…dac528), proof of Lemma 6, pp.36–37, and proof of
Lemma 7, p.40: the walk-change bound. There are absolute constants `C, n₀ > 0` such that for
`n ≥ n₀`, `n^{−1/2} ≤ ε ≤ 1/2` and every `h : {0,1}ⁿ → {0,1}`:

1. (per step) for an upward or downward walk from a uniform `Y`, the probability of starting in
   `𝓑` and traversing an edge on which `h` changes at step `i + 1` is at most `2C I[h]/n`,
   whenever `i + 1 ≤ ε√n`;
2. (union bound over the steps) `Pr[Y ∈ 𝓑, h(Y) ≠ h(Y^{↑j})] ≤ 2C j I[h]/n`, and likewise
   downward, whenever `j ≤ ε√n`;
3. if moreover `I[h] ≤ 10√n` (eq. (53)), the two bounds are at most `20C/√n` and `20C j/√n`.

**Formalization Note.** A `j`-step walk is given by the law of its flipped set, a uniformly
random `j`-subset of the zero (one) coordinates; this is the law of the printed step-by-step walk.
In the range `ε ≥ n^{−1/2}` the lengths used on pp.36–37 (`t_d − 1` steps, `t_d ≤ ε√n`) and on
p.40 (`t_d ≤ max{1, ε√n} = ε√n` steps) are covered. -/
theorem walk_change :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ,
      (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε → ε ≤ 1 / 2 → ∀ h : Qubits n → Bool,
        (∀ i : ℕ, ((i : ℝ) + 1) ≤ ε * Real.sqrt n →
          upStepChange ε i h ≤ 2 * C * influence h / n ∧
            downStepChange ε i h ≤ 2 * C * influence h / n) ∧
        (∀ j : ℕ, (j : ℝ) ≤ ε * Real.sqrt n →
          upChange ε j h ≤ 2 * C * j * influence h / n ∧
            downChange ε j h ≤ 2 * C * j * influence h / n) ∧
        (influence h ≤ 10 * Real.sqrt n →
          (∀ i : ℕ, ((i : ℝ) + 1) ≤ ε * Real.sqrt n →
            upStepChange ε i h ≤ 20 * C / Real.sqrt n ∧
              downStepChange ε i h ≤ 20 * C / Real.sqrt n) ∧
          ∀ j : ℕ, (j : ℝ) ≤ ε * Real.sqrt n →
            upChange ε j h ≤ 20 * C * j / Real.sqrt n ∧
              downChange ε j h ≤ 20 * C * j / Real.sqrt n) := by sorry

end QCopyMono

