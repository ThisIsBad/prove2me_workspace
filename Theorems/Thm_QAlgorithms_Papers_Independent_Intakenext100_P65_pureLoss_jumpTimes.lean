import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P65

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakenext100.P65

open MeasureTheory Filter

open QAlgorithms.Papers.Independent.Frontier18.P14 (displacementEntry)

open QAlgorithms.Papers.Independent.Dependency50.P40 (outputFirstChoi)

open scoped ComplexConjugate Matrix Topology

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

/-- PDF p.22 (8.3)--(8.4): jump-time dependence is a positive scalar for a fixed
lost-photon count. The domain clause excludes renormalization of zero branches.
Parity tracking additionally needs fixed input parity and ideal fast QND measurements;
this operator identity itself is valid on arbitrary physical input vectors. -/
theorem pureLoss_jumpTimes (k t : ℝ) (hk : 0 < k) (ht : 0 < t) (l : ℕ)
    (times : Fin l → ℝ) (hord : Monotone times)
    (hrange : ∀ i, 0 ≤ times i ∧ times i ≤ t) :
    let g := 1 - Real.exp (-k * t)
    0 < trajectoryScalar k times g ∧
    (∀ v : FockCoordinates, fockDomain v →
      fockDomain (jumpTrajectory k t times v) ∧
      jumpTrajectory k t times v = (trajectoryScalar k times g : ℂ) • lossVector g l v) := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P65

end

