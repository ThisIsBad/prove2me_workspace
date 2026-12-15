import Mathlib
import Definitions.Def_StaticCalendar_DemandModel

namespace StaticCalendar

/-- The prices at which item `i` appears in assortment `S`. -/
def pricesOf {n m : ℕ} (S : Assortment n m) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun j => (i, j) ∈ S)

/-- The quantity of item `i` demanded in a period with offer `S` and demand `Q`, the sum of
`Q (i,j)` over the products of `i` in `S`. By `DemandModel.one_price` at most one summand is positive. -/
def itemDemand {n m : ℕ} (i : Fin n) (w : Assortment n m × Demand n m) : ℝ :=
  ∑ j ∈ pricesOf w.1 i, w.2 (i, j)

/-- Revenue of one period under static substitution with remaining inventories `c`: each product
`(i,j)` of the offered assortment sells `R(i,j) = min{cᵢ, Q}`, arXiv:1811.01077v5, p.ec9. -/
def stepRev {n m : ℕ} (p : Fin m → ℝ) (c : Fin n → ℝ) (w : Assortment n m × Demand n m) : ℝ :=
  ∑ i, ∑ j ∈ pricesOf w.1 i, p j * min (c i) (w.2 (i, j))

/-- Remaining inventories after one period: `Bₜ(i) = Bₜ₋₁(i) − Rₜ(i,j)`, p.ec9, which is
`max{0, c − Q}` (p.ec12). -/
def stepInv {n m : ℕ} (c : Fin n → ℝ) (w : Assortment n m × Demand n m) : Fin n → ℝ :=
  fun i => c i - min (c i) (itemDemand i w)

/-- The revenue of a run of `k` periods under static substitution, from starting inventories `c`,
when the offers and demands of the periods are `ω t = (Sₜ, Qₜ)`. arXiv:1811.01077v5, p.10 (model 1)
and p.ec9.

**Formalization Note.** A product of a stocked-out item stays offered and its demand is lost; the
other items' demands are unaffected. An item with `0.5` units left sells `0.5` of a unit demand. -/
def pathRev {n m : ℕ} (p : Fin m → ℝ) :
    (k : ℕ) → (Fin n → ℝ) → (Fin k → Assortment n m × Demand n m) → ℝ
  | 0, _, _ => 0
  | k + 1, c, ω => stepRev p c (ω 0) + pathRev p k (stepInv c (ω 0)) (Fin.tail ω)

end StaticCalendar
