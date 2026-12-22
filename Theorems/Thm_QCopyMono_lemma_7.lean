import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_Influence
import Definitions.Def_QCopyMono_PathExperiment
import Definitions.Def_QCopyMono_ObsLaw

namespace QCopyMono

open QAlgorithms

/-- Naik, *Quantum Copy Complexity of Testing Monotonicity and Other Properties*, STOC 2027
submission (manuscript sha256 10fb4175…dac528), Lemma 7 (Variance of the path estimator), p.15
(proof in Appendix A.2, pp.39–42): for `n ≥ n₀`, `n^{−1/2} ≤ ε ≤ 1/2`, `d ∈ Dₙ` with `t_d` as in
Lemma 6, and the estimator (20) using `m ≥ 1` independent outcomes of each observable, there is
a constant `C_est > 0` such that `I[f] ≤ 2√n` implies `Var(p̂_d) ≤ C_est t_d/(m√n)` (eq. (21)).

**Formalization Note.** `C_est` and `n₀` are absolute: they are chosen before `c₀`, `n`, `ε`,
`d`, `m`, `f`. The bound holds for `t_d` built from every constant `0 < c₀ ≤ 1`, which covers
the `c₀` of Lemma 6 (the proof uses only `t_d ≤ max{1, ε√n}`, and increases `n₀` if necessary).
`Var` is the variance of `p̂_d` under the actual joint law of the `2m` measurement outcomes
(`pathSampleLaw`), a finitely supported probability measure. `d = 2^j` with `2^j ≤ n`. -/
theorem lemma_7 :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ Cest : ℝ, 0 < Cest ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ 1 →
      ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε → ε ≤ 1 / 2 →
        ∀ j : ℕ, 2 ^ j ≤ n → ∀ m : ℕ, 1 ≤ m → ∀ f : Qubits n → Bool,
          influence f ≤ 2 * Real.sqrt n →
            ProbabilityTheory.variance (pathEstimate m)
                (pathSampleLaw n ε (pathLen c₀ ε n ((2 : ℝ) ^ j)) m f) ≤
              Cest * (pathLen c₀ ε n ((2 : ℝ) ^ j) : ℝ) / (m * Real.sqrt n) := by sorry

end QCopyMono

