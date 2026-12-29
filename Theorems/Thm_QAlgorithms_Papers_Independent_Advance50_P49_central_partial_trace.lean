import Definitions.Def_QAlgorithms_Papers_Independent_Advance50_P49

noncomputable section

namespace QAlgorithms.Papers.Independent.Advance50.P49

open scoped Classical Matrix ComplexConjugate Matrix.Norms.Frobenius

open MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

-- Specialize the frozen generic aliases without declaring new aliases.

local notation "Op" => (fun n : ℕ => QAlgorithms.Papers.Independent.Information100.P21.Op (Qubits n))

local notation "Vec" => (fun n : ℕ => QAlgorithms.Papers.Independent.Information100.P21.Vec (Qubits n))

-- The frozen support predicate takes the support before the operator.

local notation "WireSupported" => QAlgorithms.Papers.Independent.Information100.P69.Supported

/-- PDF p.10, Remark 1 and B7: partial trace over either factor, including l=0
and indices exceeding one or both subsystem sizes. -/
theorem central_partial_trace (nA nB l : ℕ) (hl : Even l) :
    (2 * ((nA+nB)/2) < l → central (nA+nB) l = 0) ∧
    traceLeft (registerSplit (n := nA) (m := nB) (central (nA+nB) l)) =
      (2 : ℂ)^nA • central nB l ∧
    QAlgorithms.traceRight (registerSplit (n := nA) (m := nB) (central (nA+nB) l)) =
      (2 : ℂ)^nB • central nA l := by sorry

end QAlgorithms.Papers.Independent.Advance50.P49

end

