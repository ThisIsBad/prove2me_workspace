import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P12

noncomputable section

open scoped BigOperators Matrix ComplexOrder

namespace QAlgorithms.Papers.Independent.Extend50.P12

attribute [local instance] Classical.propDecidable

/-- Proposition 5, PDF p.6, Eqs.(34)-(36). Write k=r+m with r,m>=1. The printed
last block ends with "m"; the corrected endpoint is k, uniquely determined by
the m-output-register test C in Eq.(36). P is arbitrary: neither its positivity
nor its block positivity is assumed. Complex trace nonnegativity includes its
imaginary part being zero. -/
theorem multipartite_positivity_iff
    (d r m : ℕ) (hd : 0 < d) (hr : 0 < r) (hm : 0 < m)
    (P : Matrix (Fin (r + m) → Fin d) (Fin (r + m) → Fin d) ℂ) :
    PositiveMap (productInputContraction P) ↔ InputOutputBlockPositive P := by sorry

end QAlgorithms.Papers.Independent.Extend50.P12

end

