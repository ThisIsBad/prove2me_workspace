import Definitions.Def_QAlgorithms_Papers_Independent_Advance50_P24

noncomputable section

namespace QAlgorithms.Papers.Independent.Advance50.P24

open MeasureTheory Filter

open scoped BigOperators ENNReal Topology ComplexOrder Matrix.Norms.Elementwise

open QAlgorithms.Papers.Independent.Claimed50.P39 (g)

open QAlgorithms.Papers.Independent.Support50.P06
  (BosonicPrivateCode randomizedPrivateCodePhotonBudget
   holevoMessagePrivacyCapacityNats)

open QAlgorithms.Papers.Independent.Next46.P32
  (NumberString FockKernel beamCoefficient vacuum bobMarginal charlieMarginal
   spectralEntropyNats realFockTracePair)

open QAlgorithms.Papers.Independent.Dependency50.P16 (majorizedBy)

open QAlgorithms.Papers.Independent.Renew46.P30 (passiveEntry)

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)

open QAlgorithms.Papers.Independent.Next46.P32 (FockPOVM)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Lemma 3, PDF p.5, corrected (49)--(53): full convexity and Schur-convexity.
The printed objective lacks a sum; (50)--(53) uniquely supply it. The permutation
polytope definition majorizedBy x y means y majorizes x, with equal total sums. -/
theorem optimizedLowerConvexSchur {m : ℕ} (hm : 0 < m) (N : ℝ) (hN : 0 ≤ N) :
    ConvexOn ℝ (transmissivityCube m) (fun eta => parallelLower eta N) ∧
    (∀ x ∈ transmissivityCube m, ∀ y ∈ transmissivityCube m,
      majorizedBy x y → parallelLower x N ≤ parallelLower y N) ∧
    (∀ eta ∈ transmissivityCube m, ∃ a ∈ photonBudgetAllocations m N,
      parallelLower eta N = ∑ i, lowerBound (eta i) (a i)) := by sorry

end QAlgorithms.Papers.Independent.Advance50.P24

end

