import Definitions.Def_QAlgorithms_Papers_Independent_Support50_P44

noncomputable section

namespace QAlgorithms.Papers.Independent.Support50.P44

open QAlgorithms.Papers.Independent.Dependency50.P13 (IsTraceClass compression)

open QAlgorithms.Papers.Independent.Dependency50.P21 (marginalAB)

open QAlgorithms.Papers.Independent.Renew46.P37 (classicalKL)

open Filter

open scoped ENNReal ComplexOrder Matrix

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- PDF p.23, Lemma A.1, (136): joint root-fidelity concavity and all four
cross-block conditions for equality. -/
theorem fidelity_concavity {I : Type*} [Countable I] (b : HilbertBasis I ℂ H)
    (rho rho2 sigma sigma2 : H →L[ℂ] H)
    (hrho : IsHilbertDensity b rho) (hrho2 : IsHilbertDensity b rho2)
    (hsigma : IsHilbertDensity b sigma) (hsigma2 : IsHilbertDensity b sigma2)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * hilbertFidelity b rho sigma + (1-p) * hilbertFidelity b rho2 sigma2 ≤
      hilbertFidelity b (hilbertMix p rho rho2) (hilbertMix p sigma sigma2) ∧
    (OrthogonalBlocks rho rho2 sigma sigma2 →
      hilbertFidelity b (hilbertMix p rho rho2) (hilbertMix p sigma sigma2) =
        p * hilbertFidelity b rho sigma + (1-p) * hilbertFidelity b rho2 sigma2) := by sorry

end QAlgorithms.Papers.Independent.Support50.P44

end

