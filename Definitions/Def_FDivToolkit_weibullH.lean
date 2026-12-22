import Mathlib

namespace FDivToolkit

open Classical in
/-- The Weibull generating function of display (10), Kruse, Schneider & Schweizer, SSRN 3680475
(Aug 25, 2020), §3.1, p.12:
`H(y) = (k/θ)((y + 1)^{θ/k} − 1)` for `y ≥ 0` and `H(y) = y` for `y < 0`.

**Formalization Note.** `Real.rpow` is applied only to `y + 1 ≥ 1`. The paper's parameters are
`k > 0` and `θ > max{k, 1}`; they are hypotheses wherever `weibullH` is used. -/
noncomputable def weibullH (k θ y : ℝ) : ℝ :=
  if 0 ≤ y then k / θ * ((y + 1) ^ (θ / k) - 1) else y

open Classical in
/-- The inverse of the Weibull generating function, display (11), Kruse, Schneider & Schweizer,
SSRN 3680475 (Aug 25, 2020), §3.1, p.12:
`H⁻¹(x) = ((θ/k)x + 1)^{k/θ} − 1` for `x ≥ 0` and `H⁻¹(x) = x` for `x < 0`. -/
noncomputable def weibullHinv (k θ x : ℝ) : ℝ :=
  if 0 ≤ x then (θ / k * x + 1) ^ (k / θ) - 1 else x

end FDivToolkit
