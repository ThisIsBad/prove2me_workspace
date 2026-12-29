import Mathlib
import Definitions.Def_ForestRoundingNSW_Rounding_SetFunctions
import Definitions.Def_ForestRoundingNSW_Rounding_Allocation
import Definitions.Def_ForestRoundingNSW_Rounding_BalancedRounding
import Definitions.Def_ForestRoundingNSW_Rounding_ForestCoupling
import Definitions.Def_ForestRoundingNSW_Rounding_Machine

open MeasureTheory
open ForestRoundingNSW.Rounding

theorem solution : ¬ (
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
                alg2Law f ρ y R A) := by
  rintro ⟨-, C0, P, -, h⟩
  -- one agent, no items
  have hP : InP (fun (_ : Fin 1) (_ : Fin 0) => (0 : ℝ)) :=
    ⟨fun _ _ => le_refl _, fun j => j.elim0⟩
  have hF : IsForest (fun (_ : Fin 1) (_ : Fin 0) => (0 : ℝ)) := by
    have hbot : supportGraph (fun (_ : Fin 1) (_ : Fin 0) => (0 : ℝ)) = ⊥ := by
      ext u v
      constructor
      · intro huv
        rcases u with u | u
        · rcases v with v | v
          · simp [supportGraph] at huv
          · exact v.elim0
        · exact u.elim0
      · intro huv
        exact huv.elim
    unfold IsForest
    rw [hbot]
    exact SimpleGraph.isAcyclic_bot
  have hN : ∀ _ : Fin 1, IsNMS (fun _ : Finset (Fin 0) => (0 : ℝ)) := by
    intro _
    refine ⟨rfl, fun _ _ _ => le_refl _, ?_⟩
    intro S T
    simp
  obtain ⟨-, -, ρ, -⟩ := h 1 0 (fun _ _ => 0) (fun _ _ => 0) hP hF hN
  -- a choice rule on zero items would produce an element of `Fin 0`
  exact (ρ 0 (fun _ => 0)).1.elim0
