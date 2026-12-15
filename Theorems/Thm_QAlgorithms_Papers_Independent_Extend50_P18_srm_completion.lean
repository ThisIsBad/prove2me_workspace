import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P18

noncomputable section

open scoped BigOperators Matrix ComplexOrder

namespace QAlgorithms.Papers.Independent.Extend50.P18

attribute [local instance] Classical.propDecidable

/-- SRM completion is a POVM and does not change entanglement fidelity. The raw
measurement has a separate definition, avoiding the self-reference of printed
(11) (PDF p.6, (10)-(11) and following paragraph). -/
theorem srm_completion (d N k : ℕ) (hd : 0 < d) (hk : 0 < k) (hports : 2*k ≤ N) :
    (∀ i : PortChoice N k, (srmEffect (d := d) i).PosSemidef) ∧
    (∑ i : PortChoice N k, srmEffect (d := d) i) = 1 ∧
    protocolFidelity (d := d) (N := N) (k := k) srmEffect =
      protocolFidelity (d := d) (N := N) (k := k) srmRaw := by sorry

end QAlgorithms.Papers.Independent.Extend50.P18

end

