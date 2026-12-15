import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P74

namespace QAlgorithms.Papers.Independent.Intakethird100.P74

open QAlgorithms

open scoped ComplexConjugate Matrix

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {B E S1 S2 : Type}

variable [Fintype B] [Fintype E] [Fintype S1] [Fintype S2]

variable [DecidableEq B] [DecidableEq E] [DecidableEq S1] [DecidableEq S2]

/-- PDF pp.3–4, §II.B: row-vector x G_N^T and extra conjugation on C^N.
The second equality spells out the future-bit side information of phase splitting. -/
theorem phase_encoder_duality (d : WiretapData B E S1 S2) (hd : d.Valid) :
    (∀ (n : ℕ) (x : Qubits (2 ^ n)), encodedPhaseOutput d n x =
      referenceEncoder d n * QAlgorithms.Papers.Independent.Information100.P56.productOutput (2 ^ n) (phaseBob d) (polarEncode n true x) *
        (referenceEncoder d n)ᴴ) ∧
    (∀ (n : ℕ) (i : Fin (2 ^ n)) (b : Bool), actualPhaseSplit d n i b =
      idTensorSuperop (conjSuperop (referenceEncoder d n))
        (splitOutput n true (phaseBob d) i b)) := by sorry

end

end QAlgorithms.Papers.Independent.Intakethird100.P74

