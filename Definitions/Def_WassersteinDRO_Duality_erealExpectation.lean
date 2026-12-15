import Mathlib

open MeasureTheory

namespace WassersteinDRO.Duality

/-- The expectation `E_Q[f]` of an extended-real-valued function `f` under a measure `Q`,
with the convention of Kuhn, Mohajerin Esfahani, Nguyen & Shafieezadeh-Abadeh, *Wasserstein
Distributionally Robust Optimization*, INFORMS TutORials 2019 (arXiv:1908.08729v2), p. 1–2:
"To ensure that the expectations in (1) and (2) are defined for all measurable loss functions,
we set `E_P[ℓ(ξ)] = ∞` whenever the expectations of the positive and negative parts of `ℓ(ξ)`
are both infinite." Writing `f⁺ = max(f,0)` and `f⁻ = max(-f,0)` (as `ℝ≥0∞`-valued functions,
via `EReal.toENNReal`), the value is `+∞` whenever `∫ f⁺ dQ = ∞` (which covers the case where
both parts are infinite), and the extended real number `∫ f⁺ dQ - ∫ f⁻ dQ ∈ [-∞, ∞)`
otherwise. For a `Q`-integrable real-valued `f` this is the Bochner integral `∫ f dQ`; for a
measurable `f` with exactly one infinite part it is `±∞` as usual. No junk value: every
measurable `f` receives the value the paper assigns to it. -/
noncomputable def erealExpectation {E : Type*} [MeasurableSpace E] (Q : Measure E)
    (f : E → EReal) : EReal :=
  if ∫⁻ x, (f x).toENNReal ∂Q = ⊤ then ⊤
  else ((∫⁻ x, (f x).toENNReal ∂Q : ENNReal) : EReal) -
    ((∫⁻ x, (-(f x)).toENNReal ∂Q : ENNReal) : EReal)

end WassersteinDRO.Duality
