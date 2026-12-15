import Definitions.Def_QAlgorithms_Papers_Independent_Bridge50_P34

noncomputable section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace QAlgorithms.Papers.Independent.Bridge50.P34

attribute [local instance] Classical.propDecidable Classical.decEq

-- Accepted definition providers, authorized by the independent-paper workflow.

open QAlgorithms.Papers.Independent.Information100.P08 (formation bellVector)

open QAlgorithms.Papers.Independent.Information100.P21 (FiniteLOCC)

open QAlgorithms.Papers.Independent.Support50.P42 (outcomeEntropy)

-- The supplied diagnostic timed out while elaborating the remote-control statement.

set_option maxHeartbeats 800000

/-- PDF p.3, (20)–(23): the explicit perturbation and all displayed bounds,
plus the source's dimension-order conclusion at a fixed uniformly small joint
distance. No claim of an optimal constant or distance exponent is made. -/
theorem dimensionDependence :
    (∀ (d : ℕ) (hd : 0 < d) (i : Fin d) (epsilon : ℝ),
      0 < epsilon → epsilon * d ≤ 1 →
      IsDensityMatrix (perturbedMatrix i epsilon) ∧
      fullTraceDistance (uniformMatrix d) (perturbedMatrix i epsilon) =
        2 * ((d : ℝ) - 1) * epsilon ∧
      vnEntropy (perturbedMatrix i epsilon) ≤
        (1 - epsilon * d) * Real.logb 2 d + binEntropy2 (epsilon * d) ∧
      epsilon * d * Real.logb 2 d - binEntropy2 (epsilon * d) ≤
        vnEntropy (uniformMatrix d) - vnEntropy (perturbedMatrix i epsilon) ∧
      epsilon * d * Real.logb 2 d - 1 ≤
        epsilon * d * Real.logb 2 d - binEntropy2 (epsilon * d) ∧
      fullTraceDistance (uniformMatrix d) (perturbedMatrix i epsilon) * Real.logb 2 d / 2 - 1 ≤
        vnEntropy (uniformMatrix d) - vnEntropy (perturbedMatrix i epsilon)) ∧
    (∃ (c t0 : ℝ) (d0 : ℕ), 0 < c ∧ 0 < t0 ∧ t0 ≤ 1 / Real.exp 1 ∧ 2 ≤ d0 ∧
      ∀ d : ℕ, d0 ≤ d →
      ∃ psi phi : EuclideanSpace ℂ (Fin d × Fin d), ‖psi‖ = 1 ∧ ‖phi‖ = 1 ∧
        fullTraceDistance (pureDensity psi) (pureDensity phi) ≤ t0 ∧
        c * Real.logb 2 d ≤ |vnEntropy (traceRight (pureDensity psi)) - vnEntropy (traceRight (pureDensity phi))| ∧
        formation (pureDensity psi) = vnEntropy (traceRight (pureDensity psi)) ∧
        formation (pureDensity phi) = vnEntropy (traceRight (pureDensity phi))) := by sorry

end QAlgorithms.Papers.Independent.Bridge50.P34

end

