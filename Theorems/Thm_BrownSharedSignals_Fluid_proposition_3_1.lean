import Definitions.Def_BrownSharedSignals_Fluid_GreedyPolicy

open scoped BigOperators
open BrownSharedSignals.Fluid

namespace BrownSharedSignals.Fluid

theorem proposition_3_1 {N T : ℕ} (M : Model N T)
    (lam : Multiplier M) (hlam : NonnegativeMultiplier M lam) :
    (∀ t, t ≤ T → ∀ h s,
      optimalValue M t h s ≤ lagrangian M lam t h s ∧
      lagrangian M lam t h s = penalty M lam t h + ∑ i, projectValue M lam t h i (s i)) ∧
    (∀ t < T, ∀ h i s, projectValue M lam t h i s =
      sSup (Set.range fun a => localActionValue M lam (projectValue M lam) t h i s a)) ∧
    (∀ h i s, projectValue M lam T h i s = 0) := by sorry

end BrownSharedSignals.Fluid

