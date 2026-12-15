import Mathlib

namespace CovariateSAA

/-- The minimum value `min_{z ∈ Z} h(z)` used throughout Kannan, Bayraksan & Luedtke,
*Data-Driven Sample Average Approximation with Covariate Information*, arXiv:2207.13554v1:
`v*(x)` in (1), p.5, `v̂^ER_n(x)` in (4), p.6, and `min_{w ∈ W} h(w)` in Lemma 10, p.28.

**Formalization Note** It is `sInf (h '' Z)`. Where the minimum is attained (as in the paper's
statements: `h` lower semicontinuous on a nonempty compact `Z`, or the minimizer set nonempty)
this is the minimum; Lean's `sInf` of an empty or unbounded-below set of reals is `0`, a value
the paper's statements never use. -/
noncomputable def minVal {E : Type*} (h : E → ℝ) (Z : Set E) : ℝ :=
  sInf (h '' Z)

/-- The set of minimizers `arg min_{z ∈ Z} h(z) = {z ∈ Z : h(z) ≤ h(z') for all z' ∈ Z}`
(arXiv:2207.13554v1: `S*(x)`, p.5; `Ŝ^ER_n(x)`, p.6; `W*`, Lemma 10, p.28). -/
def argminSet {E : Type*} (h : E → ℝ) (Z : Set E) : Set E :=
  {z | z ∈ Z ∧ ∀ z' ∈ Z, h z ≤ h z'}

/-- The deviation of `A` from `B` (arXiv:2207.13554v1, Notation, p.8):
`𝔻(A, B) := sup_{v ∈ A} dist(v, B)` with `dist(v, B) := inf_{w ∈ B} ‖v − w‖`.

**Formalization Note** `dist(v, B)` is `Metric.infDist v B` and the supremum is the real
`sSup` of the image of `A`. For `A` bounded and `B` nonempty (the only case the paper uses:
`A ⊆ 𝒵` compact and `B = S*(x) ≠ ∅`) the image is bounded above and this is the paper's
supremum; for `A = ∅` Lean returns `0`. -/
noncomputable def deviation {E : Type*} [PseudoMetricSpace E] (A B : Set E) : ℝ :=
  sSup ((fun v => Metric.infDist v B) '' A)

end CovariateSAA
