import Mathlib
import Definitions.Def_ReferencePricing_Myopic_Model

namespace ReferencePricing.Myopic

/-- The value function of the pricing problem (p. 417): the supremum, over all price sequences
`p_t ∈ P = [0, p̄]`, of the discounted profit `∑_{t ≥ 0} β^t Π(p_t, r_t)` along the reference path
`r_{t+1} = α r_t + (1 - α) p_t` started at `r₀`. Generic in the per-period profit `Π`. -/
noncomputable def value (prof : ℝ → ℝ → ℝ) (α β pbar r₀ : ℝ) : ℝ :=
  ⨆ p : ℕ → Set.Icc (0 : ℝ) pbar,
    ∑' t, β ^ t * prof (p t) (refPath α r₀ (fun s => (p s : ℝ)) t)

/-- The Bellman objective (2), p. 417: `W(p, r) = Π(p, r) + β V(α r + (1 - α) p)`. -/
noncomputable def bellmanObjective (prof : ℝ → ℝ → ℝ) (α β pbar p r : ℝ) : ℝ :=
  prof p r + β * value prof α β pbar (α * r + (1 - α) * p)

end ReferencePricing.Myopic
