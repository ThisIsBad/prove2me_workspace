import Mathlib
import Definitions.Def_StaticCalendar_binomMinExp

namespace StaticCalendar

/-- `Δ^{APX} = E[min{Bin(T,b/T),b}]/b`, arXiv:1811.01077v5, (9), p.14, for real `b`.

**Formalization Note.** Meaningful for `0 < b ≤ T`; every statement of the mission assumes that
or takes a limit in `T`, where it eventually holds. -/
noncomputable def deltaAPX (T : ℕ) (b : ℝ) : ℝ :=
  binomMinExp T (b / T) b / b

end StaticCalendar
