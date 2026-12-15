import Definitions.Def_ExponomialAssortment_FPTAS_Rounding

namespace ExponomialAssortment.FPTAS

theorem lemma_ec_5 (n : ℕ) (I : Instance n) (hI : Valid I) (C : ℕ)
    (hC : 1 ≤ C ∧ C ≤ n) (η : ℝ) (hη : 0 < η) (hp : ∃ i, 0 < I.price i)
    (S : Finset (Fin n)) (hS : Feasible I C S) :
    ∃ a, AverageTrajectory I η S a ∧
      (1 - η) * score I I.utility S a ≤ score I (roundedUtility I η) S a ∧
      score I (roundedUtility I η) S a ≤ (1 + η) * score I I.utility S a := by sorry

end ExponomialAssortment.FPTAS

