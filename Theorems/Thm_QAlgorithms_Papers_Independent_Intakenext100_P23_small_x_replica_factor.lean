import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P23

noncomputable section

open scoped BigOperators Topology

open Filter Set MeasureTheory

namespace QAlgorithms.Papers.Independent.Intakenext100.P23

/-- Source p.15, Eq.(72), and p.19, Eq.(83): leading small-x term of the
real-field quotient. Eta=1 is excluded because numerator and denominator
cancel there; the n=1 empty case is separately given in replica_symmetries. -/
theorem small_x_replica_factor (n : ℕ) (hn : 2 ≤ n) (eta : ℝ)
    (heta : 0 < eta) (hne : eta ≠ 1) :
    let alpha := min eta eta⁻¹
    Tendsto (fun x : ℝ => (replicaFactor n eta x - 1) / x ^ alpha)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (windingCoefficient n alpha)) ∧
    windingCoefficient n alpha =
      2 * (1 / (4 * (n : ℝ) ^ 2)) ^ alpha * (n : ℝ) * replicaP n alpha := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P23

end

