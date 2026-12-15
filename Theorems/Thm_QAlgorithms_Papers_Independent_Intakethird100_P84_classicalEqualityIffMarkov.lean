import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P84

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P84

open scoped Matrix ComplexConjugate ComplexOrder

attribute [local instance] Classical.propDecidable Classical.decEq

-- Pinned accepted definitions, inspected at their recorded source locations.

open QAlgorithms.Papers.Independent.Renew46.P35 (traceAdjoint)

open QAlgorithms.Papers.Independent.Dependency50.P21 (imaginaryPower marginalAB)

/-- Petz, arXiv:quant-ph/0209053v1, PDF p.11, (24)--(26) [2,14].
The classical interpretation of Theorem 3 retains a strictly positive joint law.
All marginals and conditional denominators are computed from that law.
Entropy equality in bits is exactly the source equality in natural units. -/
theorem classicalEqualityIffMarkov {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K]
    [Nonempty I] [Nonempty J] [Nonempty K]
    (p : I × (J × K) → ℝ) (hpos : ∀ a, 0 < p a) (hsum : ∑ a, p a = 1) :
    let rho : Matrix (I × (J × K)) (I × (J × K)) ℂ :=
      Matrix.diagonal (fun a => (p a : ℂ))
    (vnEntropy rho + vnEntropy (traceRight (traceLeft rho)) =
      vnEntropy (marginalAB rho) + vnEntropy (traceLeft rho)) ↔
    ∀ i j k, p (i, (j, k)) / (∑ l : K, p (i, (j, l))) =
      (∑ a : I, p (a, (j, k))) / (∑ a : I, ∑ l : K, p (a, (j, l))) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P84

end

