import Definitions.Def_ExponomialAssortment_FPTAS_Rounding

namespace ExponomialAssortment.FPTAS

theorem claim_ec_3 (n : ℕ) (I : Instance n) (hI : Valid I) (C : ℕ)
    (hC : 1 ≤ C ∧ C ≤ n) (η : ℝ) (hη : 0 < η) (hp : ∃ i, 0 < I.price i)
    (S : Finset (Fin n)) (hS : Feasible I C S) :
    ∃ v, RoundedScore I η false S v ∧ v ≤ revenue I S := by sorry

end ExponomialAssortment.FPTAS

