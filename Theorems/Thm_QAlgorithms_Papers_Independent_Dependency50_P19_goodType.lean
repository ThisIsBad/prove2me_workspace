import Definitions.Def_QAlgorithms_Papers_Independent_Dependency50_P19

noncomputable section

namespace QAlgorithms.Papers.Independent.Dependency50.P19

open MeasureTheory

open QAlgorithms.Papers.Independent.Information100.P32 (purity)

open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Appendix A, PDF pp.23–24, Eq.(A14): a good realized type with overlap,
positive nonnegligible weight, density-matrix distance and B,R purity bounds.
The restricted original type weights are a subprobability family; no normalization
of that family and no exact flatness of the jointly projected type state is assumed. -/
theorem goodType {R A B : Type*} [Fintype R] [Fintype A] [Fintype B]
    [DecidableEq R] [DecidableEq A] [DecidableEq B]
    [Nonempty R] [Nonempty A] [Nonempty B]
    (phi : EuclideanSpace ℂ (R × (A × B))) (hphi : IsState phi)
    (DA : Spectrum A) (DB : Spectrum B) (DR : Spectrum R)
    (hDA : DA.density = traceLeft (marginalRA (pureDensity phi)))
    (hDB : DB.density = traceLeft (marginalRB (pureDensity phi)))
    (hDR : DR.density = traceRight (pureDensity phi)) :
    ∃ c : ℝ, 0 < c ∧ ∃ iota : ℝ → ℝ,
      Filter.Tendsto iota (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (∀ delta > (0 : ℝ), 0 ≤ iota delta) ∧
      ∀ alpha > (0 : ℝ), alpha < 1/3 → ∀ delta > (0 : ℝ),
      ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
        let PA := typicalProjector DA n delta
        let PB := typicalProjector DB n delta
        let PR := typicalProjector DR n delta
        let original := blockVector n phi
        let P := Matrix.kronecker PR (Matrix.kronecker PA PB)
        let projected := normalizeProjection P original
        0 < ‖act P original‖ ∧
        ∃ z : Fin n → A, Typical DA n delta z ∧
          let T : Matrix ((Fin n → R) × ((Fin n → A) × (Fin n → B)))
              ((Fin n → R) × ((Fin n → A) × (Fin n → B))) ℂ := onAlice (spectralTypeProjector DA z)
          let pt := (T * pureDensity projected).trace.re
          let ptOriginal := (T * pureDensity original).trace.re
          let v := normalizeProjection T projected
          let vOriginal := normalizeProjection T original
          0 < pt ∧ 0 < ptOriginal ∧ IsState v ∧ IsState vOriginal ∧
          1-18*alpha ≤ ‖inner ℂ v vOriginal‖ ∧
          ptOriginal/3 ≤ pt ∧
          Real.rpow 2 (-n*(c*delta+iota delta))/3 ≤ ptOriginal/3 ∧
          traceNorm (pureDensity v-pureDensity vOriginal) ≤ 12*Real.sqrt alpha ∧
          purity (traceLeft (marginalRB (pureDensity v))) ≤
            3/(1-3*alpha) * Real.rpow 2 (-n*(vnEntropy DB.density-2*c*delta-iota delta)) ∧
          purity (traceRight (pureDensity v)) ≤
            3/(1-3*alpha) * Real.rpow 2 (-n*(vnEntropy DR.density-2*c*delta-iota delta)) := by sorry

end QAlgorithms.Papers.Independent.Dependency50.P19

end

