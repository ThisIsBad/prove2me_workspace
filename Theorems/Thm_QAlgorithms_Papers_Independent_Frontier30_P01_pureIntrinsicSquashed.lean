import Definitions.Def_QAlgorithms_Papers_Independent_Frontier30_P01

namespace QAlgorithms.Papers.Independent.Frontier30.P01

open scoped Matrix ComplexConjugate

noncomputable section

/-- arXiv:quant-ph/0608199v3, PDF pp.8,10, Eq.(18): intrinsic information
of a pure tripartite state is twice squashed entanglement of its AB marginal. -/
theorem pureIntrinsicSquashed {a b e : ℕ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (psi : EuclideanSpace ℂ ((Fin a × Fin b) × Fin e)) (hpsi : ‖psi‖ = 1) :
    2 * Dependency50.P19.squashed (traceRight (pureDensity psi)) =
      intrinsic (pureDensity psi) := by sorry

end

end QAlgorithms.Papers.Independent.Frontier30.P01

