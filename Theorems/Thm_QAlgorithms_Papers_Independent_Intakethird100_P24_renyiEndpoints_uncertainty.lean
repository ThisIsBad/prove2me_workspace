import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P24

noncomputable section

open scoped BigOperators ComplexConjugate Matrix ComplexOrder

namespace QAlgorithms.Papers.Independent.Intakethird100.P24

open QAlgorithms.Papers.Independent.Information100.P67
  (IsSubnormalized conditionalMinEntropy conditionalMaxEntropy
   smoothConditionalMinEntropy smoothConditionalMaxEntropyExtended)

open QAlgorithms.Papers.Independent.Dependency50.P35 (measured)

/-- Unnumbered Renyi endpoint consequence, PDF p.2, first paragraph, with
q from equation (2), PDF p.1. The accepted unsmoothed conditional entropies
on diagonal outcome matrices with a one-dimensional conditioning register
are exactly H_infinity and H_(1/2), including their subnormalized scaling.
The order form handles the zero state without adding opposite infinities. -/
theorem renyiEndpoints_uncertainty
    {A X Z : Type}
    [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (rho : Matrix A A ℂ) (hrho : IsSubnormalized rho)
    (M : X → Matrix A A ℂ) (N : Z → Matrix A A ℂ)
    (hM : IsPOVM M) (hN : IsPOVM N) :
    let rhoX : Matrix (X × Unit) (X × Unit) ℂ :=
      Matrix.diagonal (fun x => (effectProb (M x.1) rho : ℂ))
    let rhoZ : Matrix (Z × Unit) (Z × Unit) ℂ :=
      Matrix.diagonal (fun z => (effectProb (N z.1) rho : ℂ))
    conditionalMinEntropy rhoX ≥
      (incompatibilityBits M N : EReal) - conditionalMaxEntropy rhoZ := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P24

end

