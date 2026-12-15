import Definitions.Def_ExponomialAssortment_FPTAS_Rounding

namespace ExponomialAssortment.FPTAS

theorem revenue_identity (n : ℕ) (I : Instance n) (hI : Valid I) (C : ℕ)
    (hC : 1 ≤ C ∧ C ≤ n) (S : Finset (Fin n)) (hS : Feasible I C S) :
    revenue I S = indexedScore I S ∧ revenue I S = contributionScore I S := by sorry

end ExponomialAssortment.FPTAS

