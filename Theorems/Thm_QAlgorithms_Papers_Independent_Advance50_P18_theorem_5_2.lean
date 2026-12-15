import Definitions.Def_QAlgorithms_Papers_Independent_Advance50_P18

namespace QAlgorithms.Papers.Independent.Advance50.P18

open scoped ComplexConjugate

noncomputable section

variable {K I A : Type*} [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- PDF pp.6–7, Theorem 5.2: a PQC for n qubits yields one for 2n classical bits,
with exactly the same key law and mixed ancilla. The full output is I/2^n tensor rho0.
The proof's C_(2^(2n)) at p.6 for off-diagonal inputs is a dimensional typo for C_(2^n);
the p.7 y,z sums range over every index. Neither typo changes the theorem stated here. -/
theorem theorem_5_2 (n a N : ℕ)
    (E : KeyedUnitaryEnsemble (Fin N) (Qubits n × Qubits a))
    (anc : (Matrix (Qubits a) (Qubits a) ℂ)) (rho0 : (Matrix (Qubits n × Qubits a) (Qubits n × Qubits a) ℂ))
    (h : PQC (allPure (Qubits n)) E anc rho0) :
    ∃ Eprime : KeyedUnitaryEnsemble (Fin N) ((Qubits n × Qubits n) × Qubits a),
      Eprime.p = E.p ∧
      PQC (classicalSource (Qubits n × Qubits n)) Eprime anc (reductionOutput rho0) := by sorry

end

end QAlgorithms.Papers.Independent.Advance50.P18

