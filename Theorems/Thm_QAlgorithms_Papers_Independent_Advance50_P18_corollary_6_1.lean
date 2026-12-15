import Definitions.Def_QAlgorithms_Papers_Independent_Advance50_P18

namespace QAlgorithms.Papers.Independent.Advance50.P18

open scoped ComplexConjugate

noncomputable section

variable {K I A : Type*} [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- PDF p.9, Corollary 6.1: randomizing all n-qubit states has attainable entropy
cost exactly 2n, and every procedure in the full-environment model costs at least 2n. -/
theorem corollary_6_1 (n : ℕ) :
    (∃ E : KeyedUnitaryEnsemble (Fin n → Fin 4) (Qubits n), E = fullPauli n ∧
      BareRandomizes (allPure (Qubits n)) E (sourceMixedIdentity (Qubits n)) ∧
      keyEntropy E.p = 2 * (n : ℝ) ∧
      ∀ rho : (Matrix (Qubits n) (Qubits n) ℂ), IsDensityMatrix rho →
        encrypt E rho = sourceMixedIdentity (Qubits n)) ∧
    (∀ (a N : ℕ) (E : KeyedUnitaryEnsemble (Fin N) (Qubits n × Qubits a))
      (anc : (Matrix (Qubits a) (Qubits a) ℂ)) (rho0 : (Matrix (Qubits n × Qubits a) (Qubits n × Qubits a) ℂ)),
      ExactSourceRandomization (allPure (Qubits n)) E anc rho0 → 2 * (n : ℝ) ≤ keyEntropy E.p) := by sorry

end

end QAlgorithms.Papers.Independent.Advance50.P18

