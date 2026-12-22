import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P23

noncomputable section

open scoped BigOperators Topology

open Filter Set MeasureTheory

namespace QAlgorithms.Papers.Independent.Intakenext100.P23

/-- Source pp.11--12, (50)--(54),(56): simultaneous unitary Fourier
diagonalization, a unique constant zero mode, and definite deleted minors.
Semidefiniteness and summability are conclusions, never extra hypotheses. -/
theorem periods_fourier_diagonalization (n : ℕ) (hn : 2 ≤ n) (eta x : ℝ)
    (heta : 0 < eta) (hx : 0 < x ∧ x < 1) :
    fourierMatrix n * (fourierMatrix n).conjTranspose = 1 ∧
    (fourierMatrix n).conjTranspose * fourierMatrix n = 1 ∧
    (∀ dual : Bool,
      fourierMatrix n * imaginaryMatrix (fullPeriod n eta x dual) *
        (fourierMatrix n).conjTranspose = Matrix.diagonal (periodEigenvalue n eta x dual)) ∧
    (∀ dual : Bool, (fullPeriod n eta x dual).PosSemidef ∧
      ∀ v : Fin n → ℝ, Matrix.mulVec (fullPeriod n eta x dual) v = 0 ↔
        ∃ a : ℝ, v = fun _ => a) ∧
    (gammaMatrix n x).PosDef ∧ (dualGammaMatrix n x).PosDef ∧
    (∀ k : Fin (n - 1),
      Summable (hypergeometricTerm (((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) x) ∧
      0 < hypergeometricF (((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) x ∧
      0 < hypergeometricRatio (((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) x) ∧
    (∀ t : ℝ, 0 < t →
      Summable (thetaTerm (t • gammaMatrix n x)) ∧
      Summable (thetaTerm (t • dualGammaMatrix n x)) ∧
      0 < theta0 (t • gammaMatrix n x) ∧ 0 < theta0 (t • dualGammaMatrix n x)) := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P23

end

