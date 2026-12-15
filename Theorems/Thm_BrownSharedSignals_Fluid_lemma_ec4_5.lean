import Definitions.Def_BrownSharedSignals_Fluid_GreedyPolicy

open scoped BigOperators
open BrownSharedSignals.Fluid

namespace BrownSharedSignals.Fluid

theorem lemma_ec4_5 {N T : ℕ} (M : Model N T)
    (rlo rhi blo bhi : ℝ) (hb : Bounded M rlo rhi blo bhi)
    (u : Schedule M) (p : LocalPolicy M) (hp : DynamicFluidPolicy M u p) (v : Priority M)
    (t : ℕ) (ht : t < T) (h : History M t) (hroot : h 0 = M.initialSignal) :
    conditionalActionExpectation M (independentPolicy M p) t h
      (fun s a => mismatch
        (repair M v t s (current M h) (actionVector M a)) (actionVector M a)) ≤
      1 + Real.sqrt (bhi * M.budget t (current M h)) / blo := by sorry

end BrownSharedSignals.Fluid

