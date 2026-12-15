import Definitions.Def_BrownSharedSignals_Fluid_GreedyPolicy

open scoped BigOperators
open BrownSharedSignals.Fluid

namespace BrownSharedSignals.Fluid

theorem lemma_ec4_4 {N T : ℕ} (M : Model N T)
    (u : Schedule M) (p : LocalPolicy M) (hp : DynamicFluidPolicy M u p)
    (t : ℕ) (ht : t < T) (h : History M t) (hroot : h 0 = M.initialSignal) :
    ∀ s : State M, conditionalState M (independentPolicy M p) t h s =
      ∏ i, ∑ x : State M,
        if x i = s i then conditionalState M (independentPolicy M p) t h x else 0 := by sorry

end BrownSharedSignals.Fluid

