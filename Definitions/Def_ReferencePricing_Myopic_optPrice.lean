import Mathlib
import Definitions.Def_ReferencePricing_Myopic_value

namespace ReferencePricing.Myopic

/-- The optimal pricing policy `p*(r) = argmax_{p ∈ P} W(p, r)` (p. 417), with the paper's
convention that `argmax` is the largest maximizer: the supremum of the set of maximizers of
`W(·, r)` over `P = [0, p̄]`. -/
noncomputable def optPrice (prof : ℝ → ℝ → ℝ) (α β pbar r : ℝ) : ℝ :=
  sSup {p | p ∈ Set.Icc (0 : ℝ) pbar ∧
    ∀ p' ∈ Set.Icc (0 : ℝ) pbar, bellmanObjective prof α β pbar p' r ≤ bellmanObjective prof α β pbar p r}

/-- The optimal reference price policy `q*(r) = α r + (1 - α) p*(r)` (p. 417). -/
noncomputable def optRef (prof : ℝ → ℝ → ℝ) (α β pbar r : ℝ) : ℝ :=
  α * r + (1 - α) * optPrice prof α β pbar r

/-- The optimal state path (p. 417): `r*_0 = r₀`, `r*_{t+1} = q*(r*_t)`. -/
noncomputable def statePath (prof : ℝ → ℝ → ℝ) (α β pbar r₀ : ℝ) : ℕ → ℝ
  | 0 => r₀
  | t + 1 => optRef prof α β pbar (statePath prof α β pbar r₀ t)

/-- The optimal pricing path (p. 417): `p*_t = p*(r*_t)`. -/
noncomputable def pricePath (prof : ℝ → ℝ → ℝ) (α β pbar r₀ : ℝ) (t : ℕ) : ℝ :=
  optPrice prof α β pbar (statePath prof α β pbar r₀ t)

end ReferencePricing.Myopic
