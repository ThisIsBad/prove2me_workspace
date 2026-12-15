import Mathlib
import Definitions.Def_EqualSubsetSum_Faster_Exponents

namespace EqualSubsetSum.Faster

/-- Lemma B.1 (p. 53). `C` is continuous and increasing on `[1/9, 1/3]`, and for every `p` in this
interval there is a minimizing `q ∈ [0, (1-p)/2]` with `T(p, q) = C(p)`. -/
theorem lemma_B_1 :
    ContinuousOn Cstep (Set.Icc (1 / 9) (1 / 3)) ∧
    StrictMonoOn Cstep (Set.Icc (1 / 9) (1 / 3)) ∧
    ∀ p ∈ Set.Icc (1 / 9 : ℝ) (1 / 3), ∃ q ∈ Set.Icc (0 : ℝ) ((1 - p) / 2),
      stepTwoObjective p q = Cstep p ∧ Tstep p q = Cstep p := by sorry

end EqualSubsetSum.Faster

