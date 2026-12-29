import Mathlib
import Definitions.Def_NetServicePricing_adjusted

open Matrix

namespace NetServicePricing

/-- **Consumption trajectory at a fixed price `p` from the initial consumption `x`.**
Alizamir, Chen, Kim, Manshadi, *Impact of Network Structure on New Service Pricing*, SSRN 3236225, §4.1, p.12 ("x = (x1,...,xn) is the initial consumption vector and a fixed price p is
charged at τ = 0 … where xt evolves according to (2) (or equivalently, (4))"), with the vector form
"xt|xt−1 = (α −βp)1 + M̂xt−1" of p.11.

`fixedPriceTraj M μ α β p x t` is `x_t | x_0 = x`: `x_0 = x` and `x_{t+1} = (α − β p) 𝟏 + M̂ x_t`.

**Formalization Note** `𝟏` is the constant function `1 : Fin n → ℝ`. -/
noncomputable def fixedPriceTraj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ α β p : ℝ) (x : Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => x
  | t + 1 => (α - β * p) • (1 : Fin n → ℝ) + adjusted M μ *ᵥ fixedPriceTraj M μ α β p x t

end NetServicePricing
