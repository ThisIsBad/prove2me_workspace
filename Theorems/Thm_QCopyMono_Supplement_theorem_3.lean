import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_IsMonoTester
import Definitions.Def_QCopyMono_Supplement_IsPropTester

namespace QCopyMono

namespace Supplement

open QAlgorithms

/-- Naik, *Quantum Copy Complexity of Testing Monotonicity and Other Properties*, STOC 2027
submission (manuscript sha256 10fb4175…dac528), Theorem 3 (Additional lower bounds), p.4
(proved in §5, pp.29–32): for every `0 < ε ≤ 1/256`, any quantum algorithm requires `Ω(n²)`
copies of `|ψ_f⟩` to decide, with success probability at least `2/3`, whether `f` is
union-closed or `ε`-far from union-closed. The same holds for testing 2-monotonicity.

**Formalization Note.** The `Ω(·)` is one absolute constant `c > 0` covering both properties,
chosen before `n`, `ε`, `t` and the algorithm; the bound is uniform in `ε ∈ (0, 1/256]`. An
algorithm on `t` copies is any two-outcome joint measurement, given by its accepting effect `E`;
"success probability at least `2/3`" is two-sided error `1/3` (`IsPropTester P ε (1/3) t E`).
The statement is for every `n ≥ 2`: at `n = 1` every function is union-closed and 2-monotone, so
a `0`-copy tester succeeds; for every `n ≥ 2` some function is `1/4`-far from each property, so a
tester needs `t ≥ 1`, and `∀ n ≥ 2` is the asymptotic `Ω(n²)` with no further threshold. -/
theorem theorem_3 :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 256 →
      (∀ (t : ℕ) (E : Matrix (Fin t → X n) (Fin t → X n) ℂ),
        IsPropTester IsUnionClosed ε (1 / 3) t E → c * (n : ℝ) ^ 2 ≤ (t : ℝ)) ∧
      (∀ (t : ℕ) (E : Matrix (Fin t → X n) (Fin t → X n) ℂ),
        IsPropTester IsTwoMonotone ε (1 / 3) t E → c * (n : ℝ) ^ 2 ≤ (t : ℝ)) := by sorry

end Supplement

end QCopyMono

