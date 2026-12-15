import Mathlib
import Definitions.Def_StaticCalendar_pathRev
import Definitions.Def_StaticCalendar_period

open MeasureTheory

namespace StaticCalendar

/-- The mixture law of item `i`'s per-period demand under Algorithm 1: the law of `Qᵢ` in (EC.7),
arXiv:1811.01077v5, p.ec13, which is the CDF `F(i,p_{C,i},S_C)` of the virtual calendar, p.ec10.

**Formalization Note.** The push-forward of the one-period law under `itemDemand i`. The printed
CDF `Σ_S x(S) Σ_j F(i,j,S)` omits the atom at `0` of the periods in which item `i` is not offered and
sums to less than `1` when an assortment omits `i`; the law of (EC.7) is the intended object.
`itemDemand i` is measurable because assortments are discrete. -/
noncomputable def nuItem {n m : ℕ} (I : DemandModel n m) (x : Assortment n m → ℝ) (i : Fin n) :
    Measure ℝ :=
  (period I x).map (itemDemand i)

end StaticCalendar
