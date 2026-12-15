import Mathlib
import Definitions.Def_RobustBooking_Shared_value

namespace RobustBooking.Shared

/-- The Bellman objective of (2), p. 417: `W(p, r) = Prof(p, r) + β V(α r + (1 − α) p)`,
with `V` the sequence-problem value function `value`. -/
noncomputable def bellmanObj (Prof : ℝ → ℝ → ℝ) (α β pbar p r : ℝ) : ℝ :=
  Prof p r + β * value Prof α β pbar (α * r + (1 - α) * p)

/-- The optimal pricing policy `p*(r) = argmax_{p ∈ P} W(p, r)`, p. 417, where
"argmax refers … to the largest maximizer": the supremum of the set of maximizers of
`W(·, r)` over `P = [0, p̄]`. -/
noncomputable def optPrice (Prof : ℝ → ℝ → ℝ) (α β pbar r : ℝ) : ℝ :=
  sSup {p | p ∈ Set.Icc (0 : ℝ) pbar ∧
    ∀ p' ∈ Set.Icc (0 : ℝ) pbar, bellmanObj Prof α β pbar p' r ≤ bellmanObj Prof α β pbar p r}

/-- The optimal reference price policy `q*(r) = α r + (1 − α) p*(r)`, p. 417. -/
noncomputable def optRef (Prof : ℝ → ℝ → ℝ) (α β pbar r : ℝ) : ℝ :=
  α * r + (1 - α) * optPrice Prof α β pbar r

/-- The optimal state path `{r*_t}` from `r₀`, p. 417: `r*_0 = r₀`, `r*_{t+1} = q*(r*_t)`. -/
noncomputable def statePath (Prof : ℝ → ℝ → ℝ) (α β pbar r₀ : ℝ) : ℕ → ℝ
  | 0 => r₀
  | t + 1 => optRef Prof α β pbar (statePath Prof α β pbar r₀ t)

/-- The optimal pricing path `p*_t = p*(r*_t)`, p. 417. -/
noncomputable def pricePath (Prof : ℝ → ℝ → ℝ) (α β pbar r₀ : ℝ) (t : ℕ) : ℝ :=
  optPrice Prof α β pbar (statePath Prof α β pbar r₀ t)

/-- A steady state `p**`, p. 417: `p*(p**) = q*(p**) = p**` (with `p** ∈ P`; `q*(p**) = p**`
follows from `p*(p**) = p**`). -/
def IsSteadyState (Prof : ℝ → ℝ → ℝ) (α β pbar r : ℝ) : Prop :=
  r ∈ Set.Icc (0 : ℝ) pbar ∧ optPrice Prof α β pbar r = r

end RobustBooking.Shared
