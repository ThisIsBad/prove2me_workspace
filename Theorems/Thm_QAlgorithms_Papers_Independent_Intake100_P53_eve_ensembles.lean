import Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P53

noncomputable section

namespace QAlgorithms.Papers.Independent.Intake100.P53

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open scoped ComplexConjugate Matrix

attribute [local instance] Classical.propDecidable

/-- PDF pp.3,5--6, (18)--(21): the projected physical vector is normalized,
and density conditioning gives all displayed Eve mixtures and DR/RR ensembles.
The vectors are computed from the fixed isometry, never chosen from Gram data. -/
theorem eve_ensembles (P : CoherentHeterodyneParameters) (V : GaussianAttack P) :
    (∀ alpha beta : ℂ,
      (∀ k, Summable (fun n : ℕ => conj (coherentKet beta n) *
        V.interaction (coherentKet alpha) (n, k))) ∧
      (∀ k, eveBranch V alpha beta k = branchCoefficient V alpha beta k) ∧
      ‖eveBranch V alpha beta‖ ^ 2 = Real.pi * heterodyneDensity P alpha beta ∧
      0 < ‖eveBranch V alpha beta‖ ∧ ‖eveVector V alpha beta‖ = 1) ∧
    ∀ a b : ℝ × ℝ, 0 ≤ a.1 → 0 ≤ b.1 →
      let e := bitError P a b
      IsDensity (physicalMixture V a b) ∧
      (∀ i, IsDensity (physicalDR V a b i) ∧ IsDensity (physicalRR V a b i)) ∧
      physicalMixture V a b = ((1 / 2 : ℝ) : ℂ) •
        (((1 - e : ℝ) : ℂ) • (physicalDyad V a b false false + physicalDyad V a b true true) +
          (e : ℂ) • (physicalDyad V a b false true + physicalDyad V a b true false)) ∧
      physicalMixture V a b = ((1 / 2 : ℝ) : ℂ) •
        (physicalDR V a b false + physicalDR V a b true) ∧
      physicalMixture V a b = ((1 / 2 : ℝ) : ℂ) •
        (physicalRR V a b false + physicalRR V a b true) ∧
      (∀ i, physicalDR V a b i = ((1 - e : ℝ) : ℂ) • physicalDyad V a b i i +
        (e : ℂ) • physicalDyad V a b i (!i)) ∧
      (∀ j, physicalRR V a b j = ((1 - e : ℝ) : ℂ) • physicalDyad V a b j j +
        (e : ℂ) • physicalDyad V a b (!j) j) := by sorry

end QAlgorithms.Papers.Independent.Intake100.P53

end

