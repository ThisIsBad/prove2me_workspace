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

/-- PDF p.25, G12: every even-body phase, including l=0, is a group character. -/
theorem phase_composition (n l : ℕ) (hl : Even l) :
    bodyPhase (1 : Op n) l = 0 ∧
    (∀ V W : Op n, SymUnitary V → SymUnitary W →
      bodyPhase (W*V) l = bodyPhase W l + bodyPhase V l) ∧
    (2*(n/2)<l → ∀ V : Op n, bodyPhase V l=0) := by sorry

end QAlgorithms.Papers.Independent.Advance50.P49

end

