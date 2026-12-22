import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_IsMonoTester

namespace QCopyMono

open QAlgorithms

/-- Naik, *Quantum Copy Complexity of Testing Monotonicity and Other Properties*, STOC 2027
submission (manuscript sha256 10fb4175…dac528), Proposition 1, p.7: there is a quantum
algorithm that, given `O(n^{3/2} log(1/δ)/ε²)` copies of `|ψ_f⟩`, distinguishes monotone
functions from functions that are `ε`-far from monotone with probability at least `1 − δ`, for
`0 < δ < 1/2`.

**Formalization Note.** One absolute constant `C` is chosen before `n, ε, δ`; the effect `E`
depends on `(n, ε, δ)` only, never on `f`. `ε > 0` is the printed (unrestricted) domain, and
every `n` is allowed. `log` is natural. -/
theorem proposition_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ → δ < 1 / 2 →
      ∃ (t : ℕ) (E : Matrix (Fin t → X n) (Fin t → X n) ℂ),
        (t : ℝ) ≤ C * ((n : ℝ) ^ (3 / 2 : ℝ) * Real.log (1 / δ) / ε ^ 2) ∧
          IsMonoTester ε δ t E := by sorry

end QCopyMono

