import Definitions.Def_QAlgorithms_Papers_Independent_Information100_P49

namespace QAlgorithms.Papers.Independent.Information100.P49

open scoped BigOperators

/-- Eq. (18), PDF p.4: the exact affine envelope, joint convexity and
coordinatewise nonincrease of the moment-resolved entropy on its admissible domain. -/
theorem epsilon_affineEnvelope_convex (c : CanonicalParameters) :
    (∀ z w : ℝ, (z, w) ∈ momentDomain →
      (momentEntropy c z w : EReal) = sSup (affineEntropyValues c z w)) ∧
    ConvexOn ℝ momentDomain (fun q => momentEntropy c q.1 q.2) ∧
    (∀ z w z2 : ℝ, (z, w) ∈ momentDomain → z ≤ z2 →
      momentEntropy c z2 w ≤ momentEntropy c z w) ∧
    (∀ z w w2 : ℝ, (z, w) ∈ momentDomain → w ≤ w2 →
      momentEntropy c z w2 ≤ momentEntropy c z w) := by sorry

end QAlgorithms.Papers.Independent.Information100.P49

