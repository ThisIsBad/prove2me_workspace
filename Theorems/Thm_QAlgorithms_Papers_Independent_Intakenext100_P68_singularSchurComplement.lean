import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P68

noncomputable section

open MeasureTheory Filter

open scoped BigOperators Topology ComplexOrder

namespace QAlgorithms.Papers.Independent.Intakenext100.P68

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Dependency50.P33
  (State PureState IsSeparable IsBarycenter productCoeff)

open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)

open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex)

open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)

open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

/-- PDF p.4, Appendix Lemma 1: both singular Schur-complement equivalences.
Here n,m count matrix coordinates, not oscillator modes. Both kernel clauses
are retained, with no invertibility or positive-mode-count restriction. -/
theorem singularSchurComplement {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((Matrix.fromBlocks A C C.transpose B).PosSemidef ↔
      (∀ v : Fin m → ℝ, B.mulVec v = 0 → C.mulVec v = 0) ∧
      (A - C * hermitianInverse B * C.transpose).PosSemidef) ∧
    ((Matrix.fromBlocks A C C.transpose B).PosSemidef ↔
      (∀ v : Fin n → ℝ, A.mulVec v = 0 → C.transpose.mulVec v = 0) ∧
      (B - C.transpose * hermitianInverse A * C).PosSemidef) := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P68

end

