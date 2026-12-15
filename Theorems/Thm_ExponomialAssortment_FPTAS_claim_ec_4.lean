import Definitions.Def_ExponomialAssortment_FPTAS_Rounding

namespace ExponomialAssortment.FPTAS

theorem claim_ec_4 (n : ℕ) (I : Instance n) (hI : Valid I) (C : ℕ)
    (hC : 1 ≤ C ∧ C ≤ n) (η : ℝ) (hη : 0 < η) (hp : ∃ i, 0 < I.price i)
    (T : Finset (Fin n)) (hT : Optimal I C T) :
    ∃ v, RoundedScore I η false T v ∧ (1 - η) * revenue I T ≤ v := by sorry

end ExponomialAssortment.FPTAS

