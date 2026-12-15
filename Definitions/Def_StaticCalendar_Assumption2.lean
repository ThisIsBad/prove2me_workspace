import Mathlib
import Definitions.Def_StaticCalendar_DemandModel

open MeasureTheory

namespace StaticCalendar

/-- Assumption 2, arXiv:1811.01077v5, p.13: for all items `i`, feasible assortments `S, S'` and
prices `p_j > p_{j'}`, for all `c ∈ [0,1]`, the fraction of untruncated demand sold is larger at the
higher price:
`E_{Q∼F(i,j,S)}[min{c,Q}] / E_{Q∼F(i,j,S)}[Q] ≥ E_{Q'∼F(i,j',S')}[min{c,Q'}] / E_{Q'∼F(i,j',S')}[Q']`.

**Formalization Note.** Cross-multiplied: the ratio form is `0/0` when a mean vanishes. When both
means are positive the two forms are equivalent, and when a mean is `0` the product form holds
with both sides `0`. The expectations are taken under the joint law, whose `(i,j)` marginal is
`F(i,j,S)`. For `(i,j) ∉ S` the inequality reads `0 ≤ 0`. -/
def Assumption2 {n m : ℕ} (I : DemandModel n m) : Prop :=
  ∀ i : Fin n, ∀ S ∈ I.family, ∀ S' ∈ I.family, ∀ j j' : Fin m, I.p j' < I.p j →
    ∀ c ∈ Set.Icc (0 : ℝ) 1,
      (∫ Q, min c (Q (i, j')) ∂I.D S') * I.q S i j ≤ (∫ Q, min c (Q (i, j)) ∂I.D S) * I.q S' i j'

end StaticCalendar
