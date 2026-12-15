import Definitions.Def_ExponomialAssortment_FPTAS_Rounding

namespace ExponomialAssortment.FPTAS

theorem theorem_3 (n : ℕ) (I : Instance n) (hI : Valid I) (C : ℕ)
    (hC : 1 ≤ C ∧ C ≤ n) (η : ℝ) (hη : 0 < η) (hp : ∃ i, 0 < I.price i) :
    TotalRounded I C η ∧ (∃ S v, RoundedOptimal I C η false S v) ∧
    ∀ S v T, RoundedOptimal I C η false S v → Optimal I C T →
      (1 - η) * revenue I T ≤ revenue I S := by sorry

end ExponomialAssortment.FPTAS

