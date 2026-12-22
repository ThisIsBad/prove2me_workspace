import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_IsMonoTester
import Definitions.Def_QCopyMono_ViolatedEdge

namespace QCopyMono

open QAlgorithms

/-- Naik, *Quantum Copy Complexity of Testing Monotonicity and Other Properties*, STOC 2027
submission (manuscript sha256 10fb4175…dac528), Theorem 4, p.11 ([PRW22, Theorem 2.9], cited and
not proved in the paper): there is an absolute constant `κ > 0` such that for every
`f : {0,1}ⁿ → {0,1}` that is `ε`-far from monotone and every red/blue coloring `col` of `E⁻_f`,
`E_x[√(I⁻_{f,col}(x))] ≥ κ ε` (eq. (11)).

**Formalization Note.** A coloring is a function on ordered pairs (lower, upper), read only on
violated edges (`true` = red). `κ` is chosen before `n`, `f`, `ε`, `col`. -/
theorem theorem_4 :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (n : ℕ) (f : Qubits n → Bool) (ε : ℝ)
      (col : Qubits n → Qubits n → Bool), IsFar ε f →
        κ * ε ≤ (∑ x : Qubits n, Real.sqrt (inflMinus f col x)) / 2 ^ n := by sorry

end QCopyMono

