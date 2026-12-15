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

/-- PDF p.3, Proposition 3: epsilon is positive as in the preceding paragraph.
The stopping index is N=k+1; the strict real bound and +1 in (8) are retained,
without rounding. Condition (6) is >=iJ, not the proof's >=0 typo. -/
theorem strictMarginFiniteStopping {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (g : CovarianceBlocks n m) (hg : IsPhysicalCovariance g) (U : Cov n) (V : Cov m)
    (hU : IsCM U) (hV : IsCM V) (hdom : DominatesLocalCovariances g U V)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (hmargin : (complexify U - Complex.I • complexify (interleavedJ n) -
      (epsilon : ℂ) • (1 : Matrix (QuadratureIndex n) (QuadratureIndex n) ℂ)).PosSemidef) :
    ∃ k : ℕ, ((k + 1 : ℕ) : ℝ) <
      (QAlgorithms.traceNorm (complexify g.A) - 2 * (n : ℝ)) / epsilon + 1 ∧
      Uncertainty (lowerWitness (tail g k)) := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P68

end

