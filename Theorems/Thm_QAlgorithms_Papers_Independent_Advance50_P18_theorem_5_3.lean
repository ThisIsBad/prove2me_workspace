import Definitions.Def_QAlgorithms_Papers_Independent_Advance50_P18

namespace QAlgorithms.Papers.Independent.Advance50.P18

open scoped ComplexConjugate

noncomputable section

variable {K I A : Type*} [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- PDF p.8, Theorem 5.3 (introduced on p.7): m-bit computational-basis messages
require at least m bits of Shannon key entropy, even with an arbitrary mixed ancilla. -/
theorem theorem_5_3 (m a N : ℕ)
    (E : KeyedUnitaryEnsemble (Fin N) (Qubits m × Qubits a))
    (anc : (Matrix (Qubits a) (Qubits a) ℂ)) (rho0 : (Matrix (Qubits m × Qubits a) (Qubits m × Qubits a) ℂ))
    (h : PQC (classicalSource (Qubits m)) E anc rho0) :
    (m : ℝ) ≤ keyEntropy E.p := by sorry

end

end QAlgorithms.Papers.Independent.Advance50.P18

