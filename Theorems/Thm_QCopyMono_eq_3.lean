import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_IsMonoTester
import Definitions.Def_QCopyMono_Influence

namespace QCopyMono

open QAlgorithms

/-- Naik, *Quantum Copy Complexity of Testing Monotonicity and Other Properties*, STOC 2027
submission (manuscript sha256 10fb4175…dac528), §3.1, p.7, eq. (3) (the classical edge-tester
bound, cited to [Gol+00]): for `n ≥ 1`, `f ∈ MONₙ ⟹ p = 0` and
`dist(f, MONₙ) ≥ ε ⟹ p ≥ ε/n`.

**Formalization Note.** `ε` is any real number (for `ε ≤ 0` the second clause is immediate
from `p ≥ 0`; for `ε > 1/2` no function is `ε`-far). -/
theorem eq_3 (n : ℕ) (hn : 1 ≤ n) :
    (∀ f : Qubits n → Bool, Monotone f → edgeViolProb f = 0) ∧
      ∀ (ε : ℝ) (f : Qubits n → Bool), IsFar ε f → ε / n ≤ edgeViolProb f := by sorry

end QCopyMono

