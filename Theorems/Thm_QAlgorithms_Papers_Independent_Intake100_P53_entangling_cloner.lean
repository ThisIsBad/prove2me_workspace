import Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P53

noncomputable section

namespace QAlgorithms.Papers.Independent.Intake100.P53

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open scoped ComplexConjugate Matrix

attribute [local instance] Classical.propDecidable

/-- PDF p.6, (27)--(28): physical finite-squeezing realization of Gaussian
noise. R(eta) in (27) means R(theta) with sqrt(eta)=cos(theta/2), resolved by
explicit number-basis action. eta=1 with delta>0 is not this realization. -/
theorem entangling_cloner (kappa eta r gamma : ℝ) (hk : 0 < kappa)
    (he : 0 < eta) (he1 : eta < 1) (hr : 0 ≤ r) :
    (∀ delta : ℝ, 0 ≤ delta → ∃ r0 : ℝ, 0 ≤ r0 ∧
      delta = 2 * (1 - eta) * Real.sinh r0 ^ 2) ∧
    let P : CoherentHeterodyneParameters := ⟨kappa, eta, 2 * (1 - eta) * Real.sinh r ^ 2,
      hk, he, he1.le, mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr he1.le)) (sq_nonneg _)⟩
    ∀ alpha : ℂ,
      (∀ z, clonerVector eta r gamma alpha z = clonerCoefficient eta r gamma alpha z) ∧
      ‖clonerVector eta r gamma alpha‖ = 1 ∧
      ∀ m n : ℕ,
        Summable (fun z : ℕ × ℕ => clonerVector eta r gamma alpha (m, z) *
          conj (clonerVector eta r gamma alpha (n, z))) ∧
        (∑' z : ℕ × ℕ, clonerVector eta r gamma alpha (m, z) *
          conj (clonerVector eta r gamma alpha (n, z))) =
          receivedState P alpha (fockKet n) m := by sorry

end QAlgorithms.Papers.Independent.Intake100.P53

end

