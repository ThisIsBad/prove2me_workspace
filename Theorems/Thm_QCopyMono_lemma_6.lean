import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_IsMonoTester
import Definitions.Def_QCopyMono_Influence
import Definitions.Def_QCopyMono_PathExperiment

namespace QCopyMono

open QAlgorithms

/-- Naik, *Quantum Copy Complexity of Testing Monotonicity and Other Properties*, STOC 2027
submission (manuscript sha256 10fb4175…dac528), Lemma 6 (Path soundness), p.13 (proof in
Appendix A.1, pp.35–39): there are absolute constants `c₀, c₁, n₀ > 0` such that for `n ≥ n₀`,
`0 < ε ≤ 1/2`, `t_d = max{1, ⌊c₀ ε √n d^{−5/8}⌋}` for `d ∈ Dₙ = {1, 2, 4, …, 2^{⌊log₂ n⌋}}`, and
`f` `ε`-far from monotone with `I[f] ≤ 2√n`, some `d ∈ Dₙ` has
`p_{t_d}(f) ≥ c₁ ε t_d d^{3/8}/n`.

**Formalization Note.** `d = 2^j` with `2^j ≤ n`. The constant `c₀` is also asserted to satisfy
`c₀ ≤ 1` (the proof chooses `c₀ ≤ min{1/40, c/(20000C)}`), so that the lengths `t_d` of this
lemma are lengths to which Lemma 7 applies ("with `t_d` as in Lemma 6"). -/
theorem lemma_6 :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < c₁ ∧ ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ f : Qubits n → Bool,
        IsFar ε f → influence f ≤ 2 * Real.sqrt n →
          ∃ j : ℕ, 2 ^ j ≤ n ∧
            c₁ * ε * (pathLen c₀ ε n ((2 : ℝ) ^ j) : ℝ) * ((2 : ℝ) ^ j) ^ (3 / 8 : ℝ) / n ≤
              pathProb ε (pathLen c₀ ε n ((2 : ℝ) ^ j)) f := by sorry

end QCopyMono

