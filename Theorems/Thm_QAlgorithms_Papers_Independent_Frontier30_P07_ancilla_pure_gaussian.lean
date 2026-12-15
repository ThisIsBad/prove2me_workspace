import Definitions.Def_QAlgorithms_Papers_Independent_Frontier30_P07

noncomputable section

open Filter MeasureTheory

open scoped Topology ComplexOrder ENNReal

namespace QAlgorithms.Papers.Independent.Frontier30.P07

/-- The actual pure Gaussian ancilla state and its covariance, PDF p.9,
using the environmental Weyl operators (12)–(13) on PDF p.8.
The constant L2 vector has norm one, its characteristic function is the
printed exp(-Nc|z1|^2-|z2|^2/(4Nc)), and its physical-coordinate covariance is
diag(Nc,Nc,1/(4Nc),1/(4Nc)). Thus every canonical pair has variance product 1/4.
-/
theorem ancilla_pure_gaussian (Nc : ℝ) (hNc : 0 < Nc) :
    noiseMeasure Nc Set.univ = 1 ∧
    EnvironmentWeylRealized Nc ∧
    (∀ᵐ z ∂noiseMeasure Nc, environmentVacuum Nc z = 1) ∧
    ‖environmentVacuum Nc‖ = 1 ∧
    (∀ z1 z2 : ℂ,
      inner (𝕜 := ℂ) (environmentVacuum Nc)
        (environmentWeyl Nc z1 z2 (environmentVacuum Nc)) =
      Complex.exp (((-Nc * Complex.normSq z1 - Complex.normSq z2 / (4 * Nc) : ℝ) : ℂ))) ∧
    HasEnvironmentGaussianCovariance Nc (environmentVacuum Nc)
      (environmentCovariance Nc) := by sorry

end QAlgorithms.Papers.Independent.Frontier30.P07

end

