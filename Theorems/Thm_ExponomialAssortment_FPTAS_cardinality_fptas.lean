import Definitions.Def_ExponomialAssortment_FPTAS_Computation

namespace ExponomialAssortment.FPTAS

theorem cardinality_fptas :
    Normalization ∧
    (∀ (n : ℕ) (I : Instance n), Valid I → ∀ C, 1 ≤ C → C ≤ n →
      ∀ η : ℝ, 0 < η → (∃ i, 0 < I.price i) →
      ∀ l f, bestSingle I η l →
      ∀ T w, RoundedOptimal I C η true T w → firstProduct I T f →
      ∀ S v, PrunedOptimal I C η l f S v →
      ∀ O, Optimal I C O → (1 - η)^4 * revenue I O ≤ revenue I S) ∧
    (∀ (n : ℕ) (I : Instance n), Valid I → ∀ C, 1 ≤ C → C ≤ n →
      ∀ ε : ℝ, 0 < ε → ∃ S, SchemeOutput I C ε S ∧ RevenueGuarantee I C ε S) ∧
    ∃ (M : BinaryMachine) (c d : ℕ), 0 < c ∧ ∀ q : RationalInput,
      InputValid q → ∃ (S : Finset (Fin q.n)) (t : ℕ),
        MachineRuns M (encodeInput q) (encodeSet S) t ∧ t ≤ HeadlineBound c d q ∧
        EncodedSchemeOutput q S ∧ q.outside ∈ S ∧ S.card ≤ q.capacity ∧
        ∀ T : Finset (Fin q.n), q.outside ∈ T → T.card ≤ q.capacity →
          (1 - (q.accuracy : ℝ)) * inputRevenue q T ≤ inputRevenue q S ∧
          ((q.accuracy : ℝ) < 1 →
            (1 - (q.accuracy : ℝ) / 4)^4 * inputRevenue q T ≤ inputRevenue q S) := by sorry

end ExponomialAssortment.FPTAS

