import Mathlib
import Definitions.Def_PrettyGoodShadow_coinEntropy

namespace PrettyGoodShadow

/-- **Binary relative entropy** `D(Ber(θ) ∥ Ber(a)) = θ log(θ/a) + (1 − θ) log((1 − θ)/(1 − a))` in nats
(arXiv:2610.06781, sha256 bd055b7d…, eq. (26)–(27), p.27).

**Formalization Note** At every use `θ ∈ [0, 1]` and `a ∈ (0, 1)`; a term with `θ = 0` or `1 − θ = 0` vanishes,
as in the convention `0 log 0 = 0`. -/
noncomputable def klBern (θ a : ℝ) : ℝ :=
  θ * Real.log (θ / a) + (1 - θ) * Real.log ((1 - θ) / (1 - a))

/-- **Risk of the Laplace estimator** `E_{z ∼ Ber(θ)^m} D(Ber(θ) ∥ Ber(θ̂_m))`, with
`θ̂_m = (z_1 + … + z_m + 1)/(m + 2)` (arXiv:2610.06781, sha256 bd055b7d…, p.27). -/
noncomputable def laplaceRisk (m : ℕ) (θ : ℝ) : ℝ :=
  ∑ z : Fin m → Bool, coinWeight θ z *
    klBern θ (((∑ i, if z i then (1 : ℝ) else 0) + 1) / ((m : ℝ) + 2))

end PrettyGoodShadow
