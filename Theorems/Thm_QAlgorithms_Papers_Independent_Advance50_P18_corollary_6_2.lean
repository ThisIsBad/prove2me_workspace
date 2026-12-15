import Definitions.Def_QAlgorithms_Papers_Independent_Advance50_P18

namespace QAlgorithms.Papers.Independent.Advance50.P18

open scoped ComplexConjugate

noncomputable section

variable {K I A : Type*} [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- PDF p.9, Corollary 6.2: randomizing arbitrary tensor products of real qubits
has attainable entropy cost exactly n, and every full-environment procedure costs at least n. -/
theorem corollary_6_2 (n : ℕ) :
    (∃ E : KeyedUnitaryEnsemble (Qubits n) (Qubits n), E = realPauli n ∧
      BareRandomizes (realProductSource n) E (sourceMixedIdentity (Qubits n)) ∧
      keyEntropy E.p = (n : ℝ)) ∧
    (∀ (a N : ℕ) (E : KeyedUnitaryEnsemble (Fin N) (Qubits n × Qubits a))
      (anc : (Matrix (Qubits a) (Qubits a) ℂ)) (rho0 : (Matrix (Qubits n × Qubits a) (Qubits n × Qubits a) ℂ)),
      ExactSourceRandomization (realProductSource n) E anc rho0 → (n : ℝ) ≤ keyEntropy E.p) := by sorry

end

end QAlgorithms.Papers.Independent.Advance50.P18

