import Mathlib
import Definitions.Def_StaticCalendar_rho

namespace StaticCalendar

/-- The virtual price `p_{C,i}`, arXiv:1811.01077v5, p.ec10:
`Σ_{S∈𝒮} x(S) Σ_{j:(i,j)∈S} p_j q(i,j,S) / Σ_{S∈𝒮} x(S) Σ_{j:(i,j)∈S} q(i,j,S)`.

**Formalization Note.** The paper defines it only on items offered with positive probability.
When `ρᵢ = 0` Lean's value is `0`, which is harmless: for feasible `x` the numerator is `0` too, and
such an item contributes nothing to any revenue. -/
noncomputable def pC {n m : ℕ} (I : DemandModel n m) (x : Assortment n m → ℝ) (i : Fin n) : ℝ :=
  (∑ S ∈ I.family, x S * ∑ j ∈ Finset.univ.filter (fun j => (i, j) ∈ S), I.p j * I.q S i j) /
    rho I x i

end StaticCalendar
