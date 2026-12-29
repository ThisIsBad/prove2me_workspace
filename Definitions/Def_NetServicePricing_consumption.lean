import Mathlib
import Definitions.Def_NetServicePricing_adjusted

open Matrix

namespace NetServicePricing

/-- **Consumption trajectory under the policy `(τ, p)`, from `x₀ = 0`.**
Alizamir, Chen, Kim, Manshadi, *Impact of Network Structure on New Service Pricing*, SSRN 3236225, (2), p.9, in the vector form of p.11, "xt|xt−1 = (α −βp)1 + M̂xt−1", with "x0 = 0" and
"p1 = ... = pτ = 0 and pτ+1 = pτ+2 = ... = p" (p.10).

`consumption M μ α β τ p t` is the vector `x_t`: `x₀ = 0` and
`x_{t+1} = (α − β p_{t+1}) 𝟏 + M̂ x_t`, where `p_s = 0` for `s ≤ τ` and `p_s = p` for `s > τ`.

**Formalization Note** `𝟏` is the constant function `1 : Fin n → ℝ`. The paper's periods are
`t = 1, 2, …`; here period `t + 1` is computed from period `t`, with `x 0 = 0`. -/
noncomputable def consumption {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ α β : ℝ) (τ : ℕ) (p : ℝ) :
    ℕ → Fin n → ℝ
  | 0 => 0
  | t + 1 => (α - β * (if t + 1 ≤ τ then 0 else p)) • (1 : Fin n → ℝ) +
      adjusted M μ *ᵥ consumption M μ α β τ p t

end NetServicePricing
