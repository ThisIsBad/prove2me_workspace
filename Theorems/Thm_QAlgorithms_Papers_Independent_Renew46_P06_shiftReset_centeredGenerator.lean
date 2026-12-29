import Definitions.Def_QAlgorithms_Papers_Independent_Renew46_P06

noncomputable section

open Filter MeasureTheory

open scoped BigOperators ENNReal

namespace QAlgorithms.Papers.Independent.Renew46.P06

open QAlgorithms.Papers.Independent.Dependency50.P13
  (TraceClass State NuclearRepresentation traceNormValue operatorTrace)

open QAlgorithms.Papers.Independent.Claimed50.P50
  (ContractionSemigroup DynamicalSemigroup IsCPOnBoundedOperators
    IsUnitalQDS IsRelaxingEvolution)

open QAlgorithms.Papers.Independent.Next46.P09
  (TraceDynamicalSemigroup InTraceGeneratorGraph TraceGeneratorDomain
    DomainPerturbation IsMinimalPerturbation)

/-- PDF pp.5–6, Lemma 4: X0 is computed from X and Omega; both membership and
actual generator value are retained. No converse domain assertion is added. -/
theorem shiftReset_centeredGenerator (b : HilbertBasis ℕ ℂ HalfLine)
    (Omega : State b) (W : ContractionSemigroup HalfLine) (hShift : IsLeftShift W)
    (Szero : TraceEvolution b) (Tzero : Evolution) (hPair : IsShiftPair b W Szero Tzero)
    (P : DomainPerturbation Szero) (S : TraceEvolution b) (T : Evolution)
    (hReset : IsResetConstruction b Szero Omega P S T)
    (X Y : (HalfLine →L[ℂ] HalfLine)) (hGenerator : InDualGeneratorGraph b T X Y) :
    let Xzero := X - operatorTrace b (Omega.val.val.comp X) • identityObservable
    Xzero ∈ dualGeneratorDomain b Tzero ∧ InDualGeneratorGraph b Tzero Xzero Y := by sorry

end QAlgorithms.Papers.Independent.Renew46.P06

end

