import Mathlib
import Definitions.Def_ReferencePricing_Myopic_Model

namespace ReferencePricing.Myopic

/-- The single-period profit-maximizing (myopic) price `p̃(r) = argmax_{p ∈ P} Π(p, r)` (p. 418),
with the paper's convention (p. 417) that `argmax` is the largest maximizer: the supremum of the
set of maximizers of `Π(·, r)` over `P = [0, p̄]`. -/
noncomputable def myopicPrice (prof : ℝ → ℝ → ℝ) (pbar r : ℝ) : ℝ :=
  sSup {p | p ∈ Set.Icc (0 : ℝ) pbar ∧ ∀ p' ∈ Set.Icc (0 : ℝ) pbar, prof p' r ≤ prof p r}

/-- The myopic firm's state path (p. 418): `r^M_0 = r₀`,
`r^M_{t+1} = α r^M_t + (1 - α) p̃(r^M_t)`, i.e. memory (1) driven by the myopic prices. -/
noncomputable def myopicState (prof : ℝ → ℝ → ℝ) (α pbar r₀ : ℝ) : ℕ → ℝ
  | 0 => r₀
  | t + 1 => α * myopicState prof α pbar r₀ t + (1 - α) * myopicPrice prof pbar (myopicState prof α pbar r₀ t)

/-- The myopic firm's price path (p. 418): `p^M_t = p̃(r^M_t)`. -/
noncomputable def myopicPricePath (prof : ℝ → ℝ → ℝ) (α pbar r₀ : ℝ) (t : ℕ) : ℝ :=
  myopicPrice prof pbar (myopicState prof α pbar r₀ t)

end ReferencePricing.Myopic
