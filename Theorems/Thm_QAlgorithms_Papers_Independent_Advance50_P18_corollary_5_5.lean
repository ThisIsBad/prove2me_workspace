import Definitions.Def_QAlgorithms_Papers_Independent_Advance50_P18

namespace QAlgorithms.Papers.Independent.Advance50.P18

open scoped ComplexConjugate

noncomputable section

variable {K I A : Type*} [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- PDF p.8, Corollary 5.5: real product sources require n bits of entropy and
at least 2^n key labels, allowing arbitrary complex unitaries and mixed ancillas. -/
theorem corollary_5_5 (n a N : ℕ)
    (E : KeyedUnitaryEnsemble (Fin N) (Qubits n × Qubits a))
    (anc : (Matrix (Qubits a) (Qubits a) ℂ)) (rho0 : (Matrix (Qubits n × Qubits a) (Qubits n × Qubits a) ℂ))
    (h : PQC (realProductSource n) E anc rho0) :
    (n : ℝ) ≤ keyEntropy E.p ∧ 2 ^ n ≤ N := by sorry

end

end QAlgorithms.Papers.Independent.Advance50.P18

