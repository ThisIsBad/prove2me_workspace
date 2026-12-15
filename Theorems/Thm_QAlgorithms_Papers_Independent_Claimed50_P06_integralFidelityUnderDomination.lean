import Definitions.Def_QAlgorithms_Papers_Independent_Claimed50_P06

noncomputable section

open MeasureTheory

namespace QAlgorithms.Papers.Independent.Claimed50.P06

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Lemma 10, PDF p.28, Eqs.(151)–(152); proof pp.28–29. The domination
hypotheses concern the integrated functionals. Fiber vectors may be unnormalized.
Unit vectors s and r represent sigma and rho. Testing a* a is equivalent to testing
all positive elements. Integrability of the fidelity is included so the displayed
integral cannot be a Bochner default on a nonintegrable function. -/
theorem integralFidelityUnderDomination
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) (_form : StandardForm A)
    (s r : H) (hs : ‖s‖ = 1) (hr : ‖r‖ = 1)
    (upsilon psi : ℝ → H) (hUpsilon : Continuous upsilon) (hPsi : Continuous psi)
    (hUpsilonL2 : Integrable (fun t => ‖upsilon t‖ ^ 2) recoveryMeasure)
    (hPsiL2 : Integrable (fun t => ‖psi t‖ ^ 2) recoveryMeasure)
    (hDomSigma : ∀ a : A,
      (∫ t, (vectorFunctional (upsilon t) (star (a : (H →L[ℂ] H)) * a)).re
        ∂recoveryMeasure) ≤ (vectorFunctional s (star (a : (H →L[ℂ] H)) * a)).re)
    (hDomRho : ∀ a : A,
      (∫ t, (vectorFunctional (psi t) (star (a : (H →L[ℂ] H)) * a)).re
        ∂recoveryMeasure) ≤ (vectorFunctional r (star (a : (H →L[ℂ] H)) * a)).re) :
    Continuous (fun t => vectorFidelity A (upsilon t) (psi t)) ∧
    Integrable (fun t => vectorFidelity A (upsilon t) (psi t)) recoveryMeasure ∧
    (∫ t, vectorFidelity A (upsilon t) (psi t) ∂recoveryMeasure) ≤
      vectorFidelity A s r := by sorry

end QAlgorithms.Papers.Independent.Claimed50.P06

end

