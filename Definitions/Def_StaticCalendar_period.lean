import Mathlib
import Definitions.Def_StaticCalendar_DemandModel

open MeasureTheory

namespace StaticCalendar

/-- The law of one period of Algorithm 1, arXiv:1811.01077v5, p.14: the assortment is `S` with
probability `x(S)`, and given `S` the demand has law `D S`.

**Formalization Note.** A finite mixture of the laws of `(S, Q)`, `Q ∼ D S`. It is a probability
measure when `x` is feasible. `Prod.mk S` is measurable. -/
noncomputable def period {n m : ℕ} (I : DemandModel n m) (x : Assortment n m → ℝ) :
    Measure (Assortment n m × Demand n m) :=
  ∑ S ∈ I.family, ENNReal.ofReal (x S) • (I.D S).map (Prod.mk S)

end StaticCalendar
