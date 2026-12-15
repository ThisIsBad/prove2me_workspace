import Definitions.Def_ExponomialAssortment_FPTAS_Rounding

namespace ExponomialAssortment.FPTAS

theorem claim_ec_5 (n : ℕ) (I : Instance n) (hI : Valid I) (C : ℕ)
    (hC : 1 ≤ C ∧ C ≤ n)
    (S T : Finset (Fin n)) (hS : Feasible I C S) (hT : Optimal I C T) (i : Fin n) :
    (if i ∈ S then coefficient I.utility S i * I.price i else 0) ≤ 2 * revenue I T := by sorry

end ExponomialAssortment.FPTAS

