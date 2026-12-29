import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P32

noncomputable section

open MeasureTheory Filter

open scoped BigOperators ENNReal Matrix ComplexOrder Topology

namespace QAlgorithms.Papers.Independent.Extend50.P32

open QAlgorithms.Papers.Independent.Support50.P38 (wordMass tv)

-- For the density matrices below, the characteristic-polynomial identity
-- preserves all eigenvalues with multiplicity and is equivalent to unitary
-- diagonalization with these real eigenvalues. No accuracy is assumed.

open QAlgorithms.Papers.Independent.Gap20.P17 (HasSpectrum)

/-- Proposition 3.6, PDF pp.14-15. Printed: a constant E_k^(n)(alpha) inside
the expectation. Corrected: centered histogram PREFIX statistic, as the
rowwise proof and telescoping require. n>0 is the domain of phi's 1/n;
alpha_d=0 is retained by cancellation. Independent moderation required. -/
theorem modifiedMultinomialPrefix {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (alpha : Fin d → ℝ) (hAlpha : Learning.IsDistribution alpha)
    (hSorted : Antitone alpha) (hDistinct : Function.Injective alpha)
    (k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) :
    modifiedMean alpha n (fun h => prefixMass h k - prefixMass alpha k * n) = (spectralPrefixExcessLimit alpha k).toReal := by sorry

end QAlgorithms.Papers.Independent.Extend50.P32

end

