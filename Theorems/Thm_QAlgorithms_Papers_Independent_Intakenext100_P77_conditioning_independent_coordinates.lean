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

/-- Lemma H.1, PDF p.24: disclosing the remaining jointly independent
coordinates increases conditional information about one coordinate. No
independence from Eve's variable is assumed. Fin m excludes an empty index. -/
theorem conditioning_independent_coordinates {Omega E : Type}
    [Fintype Omega] [Fintype E] {m : ℕ} {A : Fin m → Type}
    [∀ i, Fintype (A i)] (p : Law Omega)
    (key : (i : Fin m) → Omega → A i) (eve : Omega → E)
    (hind : JointIndependent p.prob key) (i : Fin m) :
    averagedConditionalInfo p.prob (key i) eve (previous key i) ≤
      averagedConditionalInfo p.prob (key i) eve (others key i) := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P77

end

