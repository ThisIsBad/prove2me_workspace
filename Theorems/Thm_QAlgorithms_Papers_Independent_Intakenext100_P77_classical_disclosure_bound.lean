import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P77

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakenext100.P77

open scoped BigOperators ComplexConjugate ComplexOrder

open QAlgorithms

-- The repair instruction authorizes imports of pinned accepted definitions.
-- These are definitions only; no imported paper theorem is used here.

open QAlgorithms.Papers.Independent.Dependency50.P47 (Law)

open QAlgorithms.Papers.Independent.Information100.P04 (Measurement)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon)

open QAlgorithms.Papers.Independent.Information100.P39 (pushLaw)

open QAlgorithms.Papers.Independent.Support50.P16 (trivialMeasurement)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Lemma H.2, PDF p.24: maximize additionally over positive-probability
outcomes of the other coordinates. Null outcomes are not experiments. -/
theorem classical_disclosure_bound {Omega E : Type}
    [Fintype Omega] [Fintype E] {m : ℕ} (hm : 1 ≤ m)
    {A : Fin m → Type} [∀ i, Fintype (A i)] (p : Law Omega)
    (key : (i : Fin m) → Omega → A i) (eve : Omega → E)
    (hind : JointIndependent p.prob key) :
    classicalMutualInfo p.prob (fun w i => key i w) eve ≤
      m * disclosureMaximum p.prob key eve := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P77

end

