import Mathlib
import Definitions.Def_StaticCalendar_Assumption2
import Definitions.Def_StaticCalendar_IsLPFeasible
import Definitions.Def_StaticCalendar_pC

open MeasureTheory

namespace StaticCalendar

/-- (EC.5), arXiv:1811.01077v5, p.ec11: under Assumption 2, for every item `i` and `c ∈ [0,1]`,
`Σ_S x(S) Σ_j p_j E[min{c,Q}] / Σ_S x(S) Σ_j E[min{c,Q}] ≥ p_{C,i}`.

**Formalization Note.** Cross-multiplied, as the printed denominator can vanish. -/
theorem eq_EC_5 {n m T : ℕ} (I : DemandModel n m) (b : Fin n → ℝ) (x : Assortment n m → ℝ)
    (h2 : Assumption2 I) (hx : IsLPFeasible I T b x) (i : Fin n) (c : ℝ)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    pC I x i * ∑ S ∈ I.family, x S * ∑ j ∈ Finset.univ.filter (fun j => (i, j) ∈ S),
        ∫ Q, min c (Q (i, j)) ∂I.D S ≤
      ∑ S ∈ I.family, x S * ∑ j ∈ Finset.univ.filter (fun j => (i, j) ∈ S),
        I.p j * ∫ Q, min c (Q (i, j)) ∂I.D S := by sorry

end StaticCalendar

