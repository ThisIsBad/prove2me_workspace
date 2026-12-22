import Mathlib
import Definitions.Def_NonmonotoneSubmod_Shared_F
import Definitions.Def_ForestRoundingNSW_Rounding_SetFunctions
import Definitions.Def_ForestRoundingNSW_Rounding_Allocation
import Definitions.Def_ForestRoundingNSW_Rounding_BalancedRounding
import Definitions.Def_ForestRoundingNSW_Rounding_Machine

open MeasureTheory NonmonotoneSubmod.Shared

namespace ForestRoundingNSW.Rounding

theorem proposition_3_4 :
    ∃ C0 : ℕ, ∃ P : Program, Admissible P ∧
      ∀ (n m : ℕ) (v : Fin n → Finset (Fin m) → ℝ) (G : Finset (Fin m))
        (E : Fin n → Finset (Fin m)) (x : Fin n → Fin m → ℝ) (f : Fin n → Finset (Fin m) → ℝ),
        (∀ i, Normalized (v i) ∧ SetMonotone (v i)) →
        (∀ i, E i ⊆ G) → (∀ i, i ∉ Nplus v G → E i = ∅) →
        (∀ i i' : Fin n, i ≠ i' → Disjoint (E i) (E i')) →
        InP x → SupportedOn x (Nplus v G) (remaining G E) →
        (∀ i ∈ Nplus v G, IsNMS (restrict (f i) (remaining G E)) ∧
          ∀ T ⊆ remaining G E, f i T ≤ v i T) →
        (∀ ν : Tape, HaltsWithin P (fun i => restrict (f i) (remaining G E)) ν
            (initState n m x G E) (C0 * (n + m) ^ C0 + C0)) ∧
        (∀ ν : Tape,
            (∀ i, outBundles P (fun i => restrict (f i) (remaining G E)) (initState n m x G E) ν i
              ⊆ G) ∧
            (∀ i i' : Fin n, i ≠ i' →
              Disjoint (outBundles P (fun i => restrict (f i) (remaining G E))
                  (initState n m x G E) ν i)
                (outBundles P (fun i => restrict (f i) (remaining G E))
                  (initState n m x G E) ν i')) ∧
            ∀ i ∈ Nplus v G,
              E i ⊆ outBundles P (fun i => restrict (f i) (remaining G E))
                (initState n m x G E) ν i) ∧
        ∀ i ∈ Nplus v G,
          Integrable (fun ν : Tape => Real.log (max (v i (outBundles P
            (fun i => restrict (f i) (remaining G E)) (initState n m x G E) ν i)) (B v G i)))
            tapeLaw ∧
          Real.log (max (B v G i) (max (v i (E i))
              (F (restrict (f i) (remaining G E)) (x i) / C))) ≤
            ∫ ν : Tape, Real.log (max (v i (outBundles P
              (fun i => restrict (f i) (remaining G E)) (initState n m x G E) ν i)) (B v G i))
              ∂tapeLaw := by sorry

end ForestRoundingNSW.Rounding

