import Definitions.Def_QAlgorithms_Papers_Independent_Frontier30_P01

namespace QAlgorithms.Papers.Independent.Frontier30.P01

open scoped Matrix ComplexConjugate

noncomputable section

/-- arXiv:quant-ph/0608199v3, PDF pp.14--15, Theorem 4.3, Eq.(40).
Formation uses the accepted convex roof over normalized PURE ensembles. -/
theorem intrinsicFormation {a b e : ℕ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (p : ((Fin a × Fin b) × Fin e) → ℝ) (hnonneg : ∀ x, 0 ≤ p x)
    (htotal : ∑ x, p x = 1) (hdet : EveDetermined p) :
    classicalIntrinsic p ≤ Information100.P08.formation
      (traceRight (pureDensity (qqqVector p))) := by sorry

end

end QAlgorithms.Papers.Independent.Frontier30.P01

