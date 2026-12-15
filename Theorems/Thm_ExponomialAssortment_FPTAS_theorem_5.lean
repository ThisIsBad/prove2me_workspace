import Definitions.Def_ExponomialAssortment_FPTAS_Computation

namespace ExponomialAssortment.FPTAS

theorem theorem_5 :
    (∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (I : Instance n), Valid I →
      ∀ C, 2 ≤ C → C ≤ n → ∀ η : ℝ, 0 < η → (∃ i, 0 < I.price i) →
      ∀ l f, bestSingle I η l → f ≠ I.outside →
      Set.Finite {s | Reachable I C η l f s ∧ Profitable I η l s} ∧
      (Nat.card {s // Reachable I C η l f s ∧ Profitable I η l s} : ℝ) ≤
        K * n^6 / η^2 * (Real.log (n * pmax I / pmin I))^2) ∧
    ∃ (M : BinaryMachine) (c d : ℕ), 0 < c ∧
      ∀ q : RationalInput, NormalInput q → 2 ≤ q.capacity →
      (∃ i, 0 < q.price i) → ∀ f : Fin q.n, f ≠ q.outside →
      ∃ (S : Finset (Fin q.n)) (a : ExactExpr) (t : ℕ) (l : Fin q.n),
        MachineRuns M (encodeInput q ++ encodeNat f.val)
          (encodeSet S ++ encodeExpr a) t ∧ t ≤ EvaluationBound c d q ∧
        bestSingle q.model q.accuracy l ∧
        PrunedOptimal q.model q.capacity q.accuracy l f S a.eval := by sorry

end ExponomialAssortment.FPTAS

