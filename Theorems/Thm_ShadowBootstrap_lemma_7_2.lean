import Mathlib
import Definitions.Def_ShadowBootstrap_select

open MeasureTheory

namespace ShadowBootstrap

/-- Cho, Kim, *Shadow bootstrapping: Nearly minimal-setting pure-state tomography with shallow
Clifford measurements*, arXiv:2611.06073 (version of November 2, 2026, sha256 34fab758…),
Lemma 7.2, p.28 (confidence amplification, [HKOT23, Proposition 2.4]): let `A` estimate an
unknown point `x⋆` of a metric space `(X, D)` with output `X` satisfying `Pr[D(X, x⋆) ≤ r] ≥ 2/3`.
For any `0 < δ < 1/2`, running `A` independently `O(log(1/δ))` times and selecting one output using
pairwise distances yields `X̂` with `Pr[D(X̂, x⋆) ≤ 3r] ≥ 1 − δ`.

**Formalization Note** `A`'s output law is any probability measure `μ` on a pseudometric space
with a Borel-compatible σ-algebra; the runs are `R + 1` independent copies (`Measure.pi`) with
`R + 1 ≥ c log(1/δ)` for one absolute constant `c`; the selection rule is `select` (the first output
with more than half of all outputs within `2r`). The conclusion is stated through the failure event,
`Pr[D(X̂, x⋆) > 3r] ≤ δ` (an outer-measure bound, so no measurability of the selection is needed),
which gives the printed bound. A pseudometric covers the trace distance on unit vectors used in
Theorem 7.3. -/
theorem lemma_7_2 :
    ∃ c : ℝ, ∀ (X : Type) [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
      (μ : Measure X) [IsProbabilityMeasure μ] (xstar : X) (r : ℝ),
      (2 / 3 : ENNReal) ≤ μ (Metric.closedBall xstar r) →
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ R : ℕ, c * Real.log (1 / δ) ≤ (R : ℝ) + 1 →
        Measure.pi (fun _ : Fin (R + 1) => μ) {v | 3 * r < dist (select r v) xstar}
          ≤ ENNReal.ofReal δ := by sorry

end ShadowBootstrap

