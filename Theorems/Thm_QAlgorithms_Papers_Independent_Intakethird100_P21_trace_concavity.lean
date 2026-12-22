import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P21

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P21

open scoped Matrix ComplexConjugate

open Filter

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P03
  (PureEnsemble convexRoof pureConcurrence concurrence SchmidtData schmidtVector)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF pp.4--5, (2.3): scalar concavity on [0,1] implies spectral trace
concavity on density matrices; no operator-concavity hypothesis is added. -/
theorem trace_concavity (d : ℕ) (hd : 0 < d) (f : ℝ → ℝ)
    (hf : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f)
    (rho sigma : Matrix (Fin d) (Fin d) ℂ)
    (hrho : IsDensityMatrix rho) (hsigma : IsDensityMatrix sigma)
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    p * spectralTrace f rho + (1 - p) * spectralTrace f sigma ≤
      spectralTrace f ((p : ℂ) • rho + ((1 - p : ℝ) : ℂ) • sigma) ∧
    p * marginalTangle rho + (1-p) * marginalTangle sigma ≤
      marginalTangle ((p : ℂ) • rho + ((1-p : ℝ) : ℂ) • sigma) ∧
    p * Real.sqrt (marginalTangle rho) + (1-p) * Real.sqrt (marginalTangle sigma) ≤
      Real.sqrt (marginalTangle ((p : ℂ) • rho + ((1-p : ℝ) : ℂ) • sigma)) ∧
    (∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      spectralTrace f ((U : Matrix (Fin d) (Fin d) ℂ) * rho *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) = spectralTrace f rho ∧
      marginalTangle ((U : Matrix (Fin d) (Fin d) ℂ) * rho *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) = marginalTangle rho) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P21

end

