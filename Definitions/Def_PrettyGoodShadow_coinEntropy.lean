import Mathlib

namespace PrettyGoodShadow

open MeasureTheory

/-- **Probability of a coin string** `z` under independent tosses of a coin of bias `θ`: `∏_i Ber(θ)(z_i)`,
with `true` for outcome `1` (arXiv:2610.06781, sha256 bd055b7d…, Lemma 4.13, p.27). -/
def coinWeight {n : ℕ} (θ : ℝ) (z : Fin n → Bool) : ℝ :=
  ∏ i, if z i then θ else 1 - θ

/-- **Marginal law of `z_1, …, z_n`**, conditionally i.i.d. `Ber(θ)` given `θ ∼ μ` (arXiv:2610.06781, sha256
bd055b7d…, Lemma 4.13, p.27): `Pr[z] = E_θ ∏_i Ber(θ)(z_i)`.

**Formalization Note** `μ` is a probability measure on `ℝ` carried by `[0, 1]`. The integrand is then a
bounded measurable function, so the Bochner integral is not a junk value. -/
noncomputable def coinLaw (μ : Measure ℝ) {n : ℕ} (z : Fin n → Bool) : ℝ :=
  ∫ θ, coinWeight θ z ∂μ

/-- **Shannon entropy** `H(z_1, …, z_n)` in nats (arXiv:2610.06781, sha256 bd055b7d…, Lemma 4.13, p.27), with
`−0 log 0 = 0`. -/
noncomputable def coinEntropy (μ : Measure ℝ) (n : ℕ) : ℝ :=
  ∑ z : Fin n → Bool, Real.negMulLog (coinLaw μ z)

end PrettyGoodShadow
