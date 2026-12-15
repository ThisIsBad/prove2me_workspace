import Mathlib
import Definitions.Def_StaticCalendar_DemandModel

namespace StaticCalendar

/-- Feasible solutions of CDLP-S, constraints (6)–(8), arXiv:1811.01077v5, p.11:
`T · Σ_{S∈𝒮} x(S) Σ_{j:(i,j)∈S} q(i,j,S) ≤ bᵢ` for all `i`, `Σ_{S∈𝒮} x(S) = 1`, and `x(S) ≥ 0`.

**Formalization Note.** `x` is a function on all assortments; only its values on `family` matter. -/
structure IsLPFeasible {n m : ℕ} (I : DemandModel n m) (T : ℕ) (b : Fin n → ℝ)
    (x : Assortment n m → ℝ) : Prop where
  /-- (8) -/
  nonneg : ∀ S ∈ I.family, 0 ≤ x S
  /-- (7) -/
  sum_one : ∑ S ∈ I.family, x S = 1
  /-- (6) -/
  capacity : ∀ i, (T : ℝ) * ∑ S ∈ I.family, x S *
    ∑ j ∈ Finset.univ.filter (fun j => (i, j) ∈ S), I.q S i j ≤ b i

end StaticCalendar
