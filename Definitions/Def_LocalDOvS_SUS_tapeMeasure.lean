import Mathlib
import Definitions.Def_LocalDOvS_SUS_Model

open MeasureTheory

namespace LocalDOvS.SUS

/-- The reward tape of a model (Zhang–Zheng–Lavaei, arXiv:2012.02427v2, §1.2, p.7: "We write
`ξ_{x,1}, ξ_{x,2}, …, ξ_{x,n}` as independent and identically distributed copies of `ξ_x`").
A tape is `ω : ℕ × ℕ → ℝ`; the entry `ω (x, j)` is the output of the `(j + 1)`-th simulation of
decision `x`. Under `tapeMeasure M` all entries are independent and `ω (x, j)` has law
`M.law x`, so the entries of one decision are i.i.d.

**Formalization Note.** This is Mathlib's infinite product `Measure.infinitePi` of the laws
`M.law x` over the index set `ℕ × ℕ`; it is a probability measure because every `M.law x` is.
Simulations are 0-indexed: the `j`-th entry (`j ≥ 0`) is the paper's `(j + 1)`-th copy. -/
noncomputable def tapeMeasure (M : Model) : Measure (ℕ × ℕ → ℝ) :=
  Measure.infinitePi (fun p : ℕ × ℕ => M.law p.1)

end LocalDOvS.SUS
