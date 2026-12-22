import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P21

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P21

open scoped Matrix ComplexConjugate

open Filter

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P03
  (PureEnsemble convexRoof pureConcurrence concurrence SchmidtData schmidtVector)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF p.7, (3.14)--(3.17): isotropic roofs equal the full scalar convex
envelopes; scalar ensemble minima attain. Below separability both roofs vanish.
The input state is the explicit isotropicDensityAtFidelity matrix, not a hypothesized twirl. -/
theorem convex_envelope_reduction (d : ℕ) (hd : 2 ≤ d) :
    IsConvexEnvelope (Set.Icc (1 / (d : ℝ)) 1) (constrainedSchmidtTangle d) (scalarConvexRoofAtFidelity d (constrainedSchmidtTangle d)) ∧
    IsConvexEnvelope (Set.Icc (1 / (d : ℝ)) 1) (rawC d) (scalarConvexRoofAtFidelity d (rawC d)) ∧
    (∀ F ∈ Set.Icc (1 / (d : ℝ)) 1,
      tangle (isotropicDensityAtFidelity d F) = scalarConvexRoofAtFidelity d (constrainedSchmidtTangle d) F ∧
      concurrence (isotropicDensityAtFidelity d F) = scalarConvexRoofAtFidelity d (rawC d) F ∧
      IsLeast (hullValues d (constrainedSchmidtTangle d) F) (scalarConvexRoofAtFidelity d (constrainedSchmidtTangle d) F) ∧
      IsLeast (hullValues d (rawC d) F) (scalarConvexRoofAtFidelity d (rawC d) F) ∧
      (∃ e : PureEnsemble (Fin d × Fin d),
        (∑ k, e.weight k * pureTangle (e.vector k)) = scalarConvexRoofAtFidelity d (constrainedSchmidtTangle d) F ∧
        Bridge50.P37.bipartiteHaarTwirl d true (ensembleDensity e.weight e.vector) = isotropicDensityAtFidelity d F) ∧
      (∃ e : PureEnsemble (Fin d × Fin d),
        (∑ k, e.weight k * pureConcurrence (e.vector k)) = scalarConvexRoofAtFidelity d (rawC d) F ∧
        Bridge50.P37.bipartiteHaarTwirl d true (ensembleDensity e.weight e.vector) = isotropicDensityAtFidelity d F)) ∧
    (∀ F ∈ Set.Icc (0 : ℝ) (1 / (d : ℝ)),
      tangle (isotropicDensityAtFidelity d F) = 0 ∧ concurrence (isotropicDensityAtFidelity d F) = 0) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P21

end

