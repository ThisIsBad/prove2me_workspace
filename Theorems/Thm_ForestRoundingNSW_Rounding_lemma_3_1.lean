import Mathlib
import Definitions.Def_NonmonotoneSubmod_Shared_F
import Definitions.Def_ForestRoundingNSW_Rounding_SetFunctions
import Definitions.Def_ForestRoundingNSW_Rounding_Allocation
import Definitions.Def_ForestRoundingNSW_Rounding_Machine

open NonmonotoneSubmod.Shared

namespace ForestRoundingNSW.Rounding

theorem lemma_3_1 :
    ∃ C0 : ℕ, ∃ P : Program, Admissible P ∧ NoUnif P ∧
      ∀ (n m : ℕ) (x : Fin n → Fin m → ℝ) (f : Fin n → Finset (Fin m) → ℝ),
        InP x → (∀ i, IsNMS (f i)) → ∀ ν : Tape,
          HaltsWithin P f ν (initState n m x Finset.univ (fun _ => ∅)) (C0 * (n + m) ^ C0 + C0) ∧
          InP (outMatrix P f (initState n m x Finset.univ (fun _ => ∅)) ν) ∧
          IsForest (outMatrix P f (initState n m x Finset.univ (fun _ => ∅)) ν) ∧
          (∀ i : Fin n, F (f i) (x i) ≤
            F (f i) (outMatrix P f (initState n m x Finset.univ (fun _ => ∅)) ν i)) ∧
          ∀ (i : Fin n) (j : Fin m),
            0 < outMatrix P f (initState n m x Finset.univ (fun _ => ∅)) ν i j → 0 < x i j := by sorry

end ForestRoundingNSW.Rounding

