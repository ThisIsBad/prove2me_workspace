import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P97

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P97

attribute [local instance] Classical.propDecidable Classical.decEq

local notation "A" => ({0} : Finset (Fin 4))

local notation "B" => ({1} : Finset (Fin 4))

local notation "C" => ({2} : Finset (Fin 4))

local notation "D" => ({3} : Finset (Fin 4))

/-- PDF p.5, Remark 3: every proper subset of the three constraints admits a
counterexample to the conclusion. Source correction: the printed second witness
has three-bit kets on BC; these must read |00> and |11> on that two-party register.
The theorem states irredundance itself and does not assume witness MI values. -/
theorem constraints_irredundant :
    ∀ t : Finset (Fin 3), t ≠ Finset.univ →
      ∃ q : FourPartyState, (∀ i ∈ t, constraintValue (fourPartyEntropyBits q) i = 0) ∧
        mutualValue (fourPartyEntropyBits q) C D < mutualValue (fourPartyEntropyBits q) C (A ∪ B) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P97

end

