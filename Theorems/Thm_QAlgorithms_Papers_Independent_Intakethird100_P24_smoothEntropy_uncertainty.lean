import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P24

noncomputable section

open scoped BigOperators ComplexConjugate Matrix ComplexOrder

namespace QAlgorithms.Papers.Independent.Intakethird100.P24

open QAlgorithms.Papers.Independent.Information100.P67
  (IsSubnormalized conditionalMinEntropy conditionalMaxEntropy
   smoothConditionalMinEntropy smoothConditionalMaxEntropyExtended)

open QAlgorithms.Papers.Independent.Dependency50.P35 (measured)

/-- Theorem 1, PDF p.2, equation (4) on p.1; general mixed-state proof on
pp.2--3. Both measured states are computed from the SAME subnormalized rho.
The extended order form is equivalent to the printed sum when finite and
reads +infinity >= +infinity when the smoothing balls contain zero.
No purity, projectivity, normalization, or epsilon < 1 premise is imposed.
At rho = 0 the source's rank-one purification shorthand is interpreted as
the zero extension (rank at most one), as required by its state domain. -/
theorem smoothEntropy_uncertainty
    {A B C X Z : Type}
    [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype C] [DecidableEq C] [Nonempty C]
    [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (rho : Matrix ((A × B) × C) ((A × B) × C) ℂ)
    (hrho : IsSubnormalized rho)
    (M : X → Matrix A A ℂ) (N : Z → Matrix A A ℂ)
    (hM : IsPOVM M) (hN : IsPOVM N) :
    let rhoAC : Matrix (A × C) (A × C) ℂ :=
      fun ac ad => ∑ b : B, rho ((ac.1, b), ac.2) ((ad.1, b), ad.2)
    smoothConditionalMinEntropy (measured M (traceRight rho)) epsilon ≥
      (incompatibilityBits M N : EReal) -
        smoothConditionalMaxEntropyExtended (measured N rhoAC) epsilon := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P24

end

