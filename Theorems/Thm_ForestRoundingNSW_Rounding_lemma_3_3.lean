import Mathlib
import Definitions.Def_ForestRoundingNSW_Rounding_SetFunctions
import Definitions.Def_ForestRoundingNSW_Rounding_Allocation
import Definitions.Def_ForestRoundingNSW_Rounding_BalancedRounding
import Definitions.Def_ForestRoundingNSW_Rounding_ForestCoupling
import Definitions.Def_ForestRoundingNSW_Rounding_Machine

open MeasureTheory

namespace ForestRoundingNSW.Rounding

theorem lemma_3_3 :
    (∀ (n m : ℕ) (y : Fin n → Fin m → ℝ) (f : Fin n → Finset (Fin m) → ℝ)
        (ρ : Fin n → (Fin m → ℝ) → Fin m × Fin m) (R : Rooting n m),
        InP y → IsForest y → (∀ i, IsNMS (f i)) → (∀ i, IsChoiceRule (ρ i)) → IsRooting y R →
        (∀ A ∈ (alg2Law f ρ y R).support, ∀ i i' : Fin n, i ≠ i' → Disjoint (A i) (A i')) ∧
        ∀ i : Fin n, (alg2Law f ρ y R).map (fun A => A i) = alg1Law (f i) (ρ i) (y i)) ∧
    ∃ C0 : ℕ, ∃ P : Program, Admissible P ∧
      ∀ (n m : ℕ) (y : Fin n → Fin m → ℝ) (f : Fin n → Finset (Fin m) → ℝ),
        InP y → IsForest y → (∀ i, IsNMS (f i)) →
        (∀ ν : Tape, HaltsWithin P f ν (initState n m y Finset.univ (fun _ => ∅))
            (C0 * (n + m) ^ C0 + C0)) ∧
        (∀ ν : Tape, ∀ i i' : Fin n, i ≠ i' →
            Disjoint (outBundles P f (initState n m y Finset.univ (fun _ => ∅)) ν i)
              (outBundles P f (initState n m y Finset.univ (fun _ => ∅)) ν i')) ∧
        ∃ ρ : Fin n → (Fin m → ℝ) → Fin m × Fin m, (∀ i, IsChoiceRule (ρ i)) ∧
          ∃ R : Rooting n m, IsRooting y R ∧
            ∀ A : Fin n → Finset (Fin m),
              tapeLaw {ν | outBundles P f (initState n m y Finset.univ (fun _ => ∅)) ν = A} =
                alg2Law f ρ y R A := by sorry

end ForestRoundingNSW.Rounding

