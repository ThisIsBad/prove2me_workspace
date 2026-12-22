import Definitions.Def_QAlgorithms_Papers_Independent_Dependency50_P19

noncomputable section

namespace QAlgorithms.Papers.Independent.Dependency50.P19

open MeasureTheory

open QAlgorithms.Papers.Independent.Information100.P32 (purity)

open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Appendix A and Section VII, PDF pp.12,22–23: simultaneous typical
projection, compression disturbance, rank windows and normalized marginal purities.
Frequency tolerance is chosen smaller than the requested entropy slack. -/
theorem jointTypical {R A B : Type*} [Fintype R] [Fintype A] [Fintype B]
    [DecidableEq R] [DecidableEq A] [DecidableEq B]
    [Nonempty R] [Nonempty A] [Nonempty B]
    (phi : EuclideanSpace ℂ (R × (A × B))) (hphi : IsState phi)
    (DA : Spectrum A) (DB : Spectrum B) (DR : Spectrum R)
    (hDA : DA.density = traceLeft (marginalRA (pureDensity phi)))
    (hDB : DB.density = traceLeft (marginalRB (pureDensity phi)))
    (hDR : DR.density = traceRight (pureDensity phi)) :
    ∀ eps > (0 : ℝ), ∀ delta > (0 : ℝ),
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ delta ∧ ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      let PA := typicalProjector DA n tau
      let PB := typicalProjector DB n tau
      let PR := typicalProjector DR n tau
      let original := blockVector n phi
      let P := Matrix.kronecker PR (Matrix.kronecker PA PB)
      let projected := normalizeProjection P original
      0 < ‖act P original‖ ∧ IsState projected ∧
      traceNorm (pureDensity projected - pureDensity original) ≤ eps ∧
      RankWindow n (vnEntropy DA.density) delta PA ∧
      RankWindow n (vnEntropy DB.density) delta PB ∧
      RankWindow n (vnEntropy DR.density) delta PR ∧
      purity (traceLeft (marginalRA (pureDensity projected))) ≤
        Real.rpow 2 (-n*(vnEntropy DA.density-delta)) ∧
      purity (traceLeft (marginalRB (pureDensity projected))) ≤
        Real.rpow 2 (-n*(vnEntropy DB.density-delta)) ∧
      purity (traceRight (pureDensity projected)) ≤
        Real.rpow 2 (-n*(vnEntropy DR.density-delta)) ∧
      ∃ fallback : EuclideanSpace ℂ (Fin n → A), IsState fallback ∧ act PA fallback = fallback ∧
        IsChannel (schumacher PA fallback) ∧
        traceNorm (idTensorSuperop (first (schumacher PA fallback)) (pureDensity original) -
          pureDensity original) ≤ eps := by sorry

end QAlgorithms.Papers.Independent.Dependency50.P19

end

