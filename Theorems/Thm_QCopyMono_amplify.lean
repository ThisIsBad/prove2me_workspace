import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_IsMonoTester

namespace QCopyMono

open QAlgorithms

/-- Naik, *Quantum Copy Complexity of Testing Monotonicity and Other Properties*, STOC 2027
submission (manuscript sha256 10fb4175…dac528), proof of Proposition 1, p.10, and §3.2.3,
p.16: "repeating the algorithm independently `O(log(1/δ))` times and taking the majority outcome
reduces the error probability to at most `δ`". There is an absolute `C₀ > 0` such that every
tester on `t` copies with error at most `1/3` yields, for each `0 < δ < 1/2`, a tester on `k·t`
copies with error at most `δ`, for some `k ≤ C₀ log(1/δ)`.

**Formalization Note.** The `k` runs act on disjoint blocks of the `k·t` copies; the copies are
indexed by `Fin (k * t)`, and the statement does not fix which positions form a block. `log` is
natural. -/
theorem amplify :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n t : ℕ) (ε : ℝ) (E : Matrix (Fin t → X n) (Fin t → X n) ℂ),
      IsMonoTester ε (1 / 3) t E → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        ∃ k : ℕ, (k : ℝ) ≤ C₀ * Real.log (1 / δ) ∧
          ∃ E' : Matrix (Fin (k * t) → X n) (Fin (k * t) → X n) ℂ,
            IsMonoTester ε δ (k * t) E' := by sorry

end QCopyMono

