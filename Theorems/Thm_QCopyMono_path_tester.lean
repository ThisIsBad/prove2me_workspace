import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_IsMonoTester

namespace QCopyMono

open QAlgorithms

/-- Naik, *Quantum Copy Complexity of Testing Monotonicity and Other Properties*, STOC 2027
submission (manuscript sha256 10fb4175…dac528), §3.2.3, pp.15–16 (the path tester of §3.2,
p.10): assuming `n^{−1/2} ≤ ε ≤ 1/2` and `n ≥ n₀`, monotonicity can be tested with error at
most `δ`, `0 < δ < 1/2`, from `O((n/ε³) log(1/δ))` copies of `|ψ_f⟩`.

**Formalization Note.** `n₀` and `C` are absolute and chosen before `n, ε, δ`; the effect
depends on `(n, ε, δ)` only, never on `f`. `log` is natural. -/
theorem path_tester :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n₀ ≤ n → ∀ ε δ : ℝ,
      (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε → ε ≤ 1 / 2 → 0 < δ → δ < 1 / 2 →
        ∃ (t : ℕ) (E : Matrix (Fin t → X n) (Fin t → X n) ℂ),
          (t : ℝ) ≤ C * ((n : ℝ) / ε ^ 3 * Real.log (1 / δ)) ∧ IsMonoTester ε δ t E := by sorry

end QCopyMono

