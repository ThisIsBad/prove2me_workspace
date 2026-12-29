import Mathlib

open MeasureTheory
open scoped ENNReal

namespace HighDimProb.Concentration

/-- The sub-gaussian (Orlicz `ψ₂`) norm of a real random variable `X` on a probability
space `(Ω, P)`. Vershynin, *High-Dimensional Probability* (2018), Definition 2.5.6 /
Eq. (2.13): the smallest `t > 0` such that the exponential moment `E[exp(X² / t²)]` is
*finite* and `≤ 2`, i.e.

`‖X‖_{ψ₂} := inf {t > 0 : exp(X² / t²) is integrable and E exp(X² / t²) ≤ 2}`.

**Corrected version (`_v2`) of `HighDimProb_Concentration_SubgaussianNorm`.** The norm is
valued in `ℝ≥0∞`, not `ℝ`. The retired version took `sInf` of the admissible set in `ℝ`, so a
random variable that is *not* sub-gaussian (empty admissible set) received the junk value
`sInf ∅ = 0`, and every hypothesis of the form `‖X‖_{ψ₂} ≤ K` was then satisfied vacuously by
heavy-tailed (even non-integrable) variables. Here the infimum is taken in the complete lattice
`ℝ≥0∞`, where the infimum of an empty family is `⊤`: a random variable is sub-gaussian in the
sense of Definition 2.5.6 **exactly when** `subgaussianNorm P X ≠ ⊤`, and a hypothesis
`subgaussianNorm P X ≤ K` with `K : ℝ≥0` (coerced to `ℝ≥0∞`) says precisely "`X` is
sub-gaussian with `‖X‖_{ψ₂} ≤ K`", matching the book's `K = max ‖·‖_{ψ₂}` (a finite number by
assumption). For a sub-gaussian `X` the value is `ENNReal.ofReal` of the book's infimum (2.13).

The `Integrable` conjunct is kept from the original: Mathlib's Bochner integral of a
non-integrable function is `0` by convention, so without it every `t` for which the moment is
actually infinite would vacuously satisfy `∫ … ≤ 2`. `Integrable` also carries
`AEStronglyMeasurable`, so a non-measurable `X` has norm `⊤` (the book's random variables are
measurable by convention). -/
noncomputable def subgaussianNorm {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) : ℝ≥0∞ :=
  ⨅ (t : ℝ) (_ : 0 < t) (_ : Integrable (fun ω => Real.exp ((X ω) ^ 2 / t ^ 2)) P)
    (_ : ∫ ω, Real.exp ((X ω) ^ 2 / t ^ 2) ∂P ≤ 2), ENNReal.ofReal t

end HighDimProb.Concentration
