import Mathlib
import Definitions.Def_StaticCalendar_binomMinExp

open MeasureTheory

namespace StaticCalendar

/-- Lemma EC.3, arXiv:1811.01077v5, p.ec4: if `X₁,…,X_T` are i.i.d. on `[0,1]` with mean `p` and
`Y₁,…,Y_T` are i.i.d. Bernoulli(`p`), then for `c > 0`,
`E[min{c, Σₜ Xₜ}] ≥ E[min{c, Σₜ Yₜ}]`.

**Formalization Note.** Stated for the common law `μ` of the `Xₜ`; the sum of the `Yₜ` is `Bin(T,p)`,
so the right side is `binomMinExp T p c`. The mean `p = ∫ y ∂μ` ranges over all of `[0,1]`. -/
theorem lemma_EC_3 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) (hc : 0 < c) (T : ℕ) (hT : 0 < T) :
    binomMinExp T (∫ y, y ∂μ) c ≤
      ∫ ω, min c (∑ t, ω t) ∂(Measure.pi fun _ : Fin T => μ) := by sorry

end StaticCalendar

