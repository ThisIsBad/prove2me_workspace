import Definitions.Def_QAlgorithms_Papers_Independent_Bridge50_P38

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder

open QAlgorithms

namespace QAlgorithms.Papers.Independent.Bridge50.P38

open QAlgorithms.Papers.Independent.Information100.P80 (log2)

open QAlgorithms.Papers.Independent.Information100.P63 (normalQuantile)

open QAlgorithms.Papers.Independent.Dependency50.P36
  (relativeEntropyFinite pairInformationVariance)

open QAlgorithms.Papers.Independent.Dependency50.P35
  (columnProjector pinch marginalAB marginalAC)

open QAlgorithms.Papers.Independent.Information100.P22
  (densityPurification singleUseInformation coherentInformation)

open QAlgorithms.Papers.Independent.Gap48.P23 (CompletelyPositive)

attribute [local instance] Classical.propDecidable Classical.decEq

variable {A B C : Type} [Fintype A] [DecidableEq A]

variable [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- PDF pp.10–11, Lemma 3.4: weak monotonicity for a CP map, including
non-trace-preserving and zero maps; sigma alone is a normalized state. -/
theorem weakMonotonicityUnderDephasing {d : ℕ} [NeZero d] [Nonempty B]
    (L : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hL : CompletelyPositive (L : Superop (Fin d) B))
    (U : Matrix.unitaryGroup (Fin d) ℂ)
    (sigma : Matrix (Fin d × B) (Fin d × B) ℂ) (hsigma : IsDensityMatrix sigma)
    (hinvariant : firstAction (conjSuperop (basisClock U)) sigma = sigma) :
    (1 / (d : ℝ)) * collisionExponential
      (idTensorSuperop L (pureDensity (finiteMaxEntangled (Fin d)))) sigma ≤
    collisionExponential
      (firstAction (pinch (U : Matrix (Fin d) (Fin d) ℂ)) (idTensorSuperop L
        (pureDensity (finiteMaxEntangled (Fin d))))) sigma := by sorry

end QAlgorithms.Papers.Independent.Bridge50.P38

end

