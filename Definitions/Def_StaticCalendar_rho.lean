import Mathlib
import Definitions.Def_StaticCalendar_DemandModel

namespace StaticCalendar

/-- `ρᵢ := Σ_{S∈𝒮} x(S) Σ_{j:(i,j)∈S} q(i,j,S)`, arXiv:1811.01077v5, p.ec13: the expected quantity
of item `i` demanded in one period of Algorithm 1. -/
noncomputable def rho {n m : ℕ} (I : DemandModel n m) (x : Assortment n m → ℝ) (i : Fin n) : ℝ :=
  ∑ S ∈ I.family, x S * ∑ j ∈ Finset.univ.filter (fun j => (i, j) ∈ S), I.q S i j

end StaticCalendar
