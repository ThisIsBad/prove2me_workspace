import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_IsMonoTester

namespace QCopyMono

open QAlgorithms

/-- Naik, *Quantum Copy Complexity of Testing Monotonicity and Other Properties*, STOC 2027
submission (manuscript sha256 10fb4175…dac528), Theorem 1 (Upper bound), pp.3–4: for every
`n ≥ 1`, `0 < ε ≤ 1/2` and `0 < δ < 1/2` there is a quantum algorithm that uses at most
`O(min{n^{3/2}/ε², n/ε³} log(1/δ))` copies of `|ψ_f⟩` to decide, with success probability at
least `1 − δ`, whether `f` is monotone or `ε`-far from monotone.

**Formalization Note.** The `O(·)` is one absolute constant `C`, chosen before `n, ε, δ`. The
algorithm is a two-outcome joint measurement on `t` copies, given by its accepting effect `E`
(`0 ⪯ E ⪯ 1`), which depends on `(n, ε, δ)` and not on `f`; the paper counts copies only, so
no gate or time bound is asserted. `n^{3/2}` is the real power and `log` is natural. -/
theorem theorem_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε δ : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < δ → δ < 1 / 2 →
      ∃ (t : ℕ) (E : Matrix (Fin t → X n) (Fin t → X n) ℂ),
        (t : ℝ) ≤ C * min ((n : ℝ) ^ (3 / 2 : ℝ) / ε ^ 2) ((n : ℝ) / ε ^ 3) * Real.log (1 / δ) ∧
          IsMonoTester ε δ t E := by sorry

end QCopyMono

