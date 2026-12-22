import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_IsMonoTester
import Definitions.Def_QCopyMono_Influence
import Definitions.Def_QCopyMono_PathExperiment

namespace QCopyMono

open QAlgorithms

open Classical in
/-- Naik, *Quantum Copy Complexity of Testing Monotonicity and Other Properties*, STOC 2027
submission (manuscript sha256 10fb4175…dac528), proof of Lemma 6, p.35, including eq. (53):
the truncation `f̃` of `f` to the band `𝓑` (`f̃ = f` on `𝓑`, `0` below, `1` above). For
`n ≥ 1` and `0 < ε ≤ 1/2`:

1. every violation `x ⪯ y`, `f̃(x) = 1`, `f̃(y) = 0` of `f̃` lies in `𝓑` and is a violation of `f`;
2. `p_t(f) = p_t(f̃)` for every `t ≥ 1`;
3. `Pr_x[x ∉ 𝓑] ≤ 2 exp(−2w²/n) ≤ ε/50`, and `f̃` differs from `f` on at most an `ε/50`
   fraction of inputs;
4. if `f` is `ε`-far from monotone, `f̃` is `49ε/50`-far and `ε/2`-far;
5. `I[f̃] ≤ I[f] + 8√n`, and `I[f̃] ≤ 10√n` when `I[f] ≤ 2√n` (eq. (53)). -/
theorem truncation (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (f : Qubits n → Bool) :
    (∀ x y : Qubits n, x ≤ y → truncate ε f x = true → truncate ε f y = false →
      InBand ε x ∧ InBand ε y ∧ f x = true ∧ f y = false) ∧
    (∀ t : ℕ, 1 ≤ t → pathProb ε t f = pathProb ε t (truncate ε f)) ∧
    ((Finset.univ.filter fun x : Qubits n => ¬ InBand ε x).card : ℝ) / 2 ^ n ≤
      2 * Real.exp (-2 * (bandW ε n : ℝ) ^ 2 / n) ∧
    2 * Real.exp (-2 * (bandW ε n : ℝ) ^ 2 / n) ≤ ε / 50 ∧
    relDist f (truncate ε f) ≤ ε / 50 ∧
    (IsFar ε f → IsFar (49 * ε / 50) (truncate ε f) ∧ IsFar (ε / 2) (truncate ε f)) ∧
    influence (truncate ε f) ≤ influence f + 8 * Real.sqrt n ∧
    (influence f ≤ 2 * Real.sqrt n → influence (truncate ε f) ≤ 10 * Real.sqrt n) := by sorry

end QCopyMono

