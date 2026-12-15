import Mathlib
import Definitions.Def_CountingMatroidSupport_Probability_FinDist

open scoped BigOperators
noncomputable section

namespace BrownSharedSignals.Fluid

/-- A finite nonstationary controlled Markov process with an observed external context.
The admissible real actions vary with time, state, and context; rewards are signed. -/
structure ControlledProcess (S Z : Type) [Fintype S] where
  actions : ℕ → S → Z → Finset ℝ
  zero_mem : ∀ t s z, 0 ∈ actions t s z
  action_nonneg : ∀ t s z a, a ∈ actions t s z → 0 ≤ a
  reward : ℕ → S → Z → ℝ → ℝ
  transition : ℕ → S → Z → ℝ → Arlib.Probability.FinDist S

end BrownSharedSignals.Fluid
