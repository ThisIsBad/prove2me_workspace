import Mathlib
import Definitions.Def_FlexibleNRM_Network

namespace FlexibleNRM

/-- The constraints of **linear program (8)**:
`∑_t ∑_S φ_jt(S) h_t(S) = ∑_{p ∈ R_j} y_jp` for all `j`,
`∑_j ∑_{p ∈ R_j} a_ip y_jp ≤ c_i` for all `i`, `∑_S h_t(S) = 1` for all `t`, `h ≥ 0`, `y ≥ 0`.

Zhu, Topaloglu, manuscript of November 16, 2022, Eq. (8), p.12.

**Formalization Note** `h` and `y` are total functions; the values of `h` outside the periods
`Finset.Icc 1 T` and of `y j p` at `p ∉ R j` are neither constrained nor read. -/
structure LPFeasible {n m r : ℕ} (N : Network n m r) (h : ℕ → Finset (Fin n) → ℝ)
    (y : Fin n → Fin r → ℝ) : Prop where
  /-- Expected purchases equal expected route assignments. -/
  purchases : ∀ j, ∑ t ∈ Finset.Icc 1 N.T, ∑ S : Finset (Fin n), (N.φ t).prob S j * h t S =
    ∑ p ∈ N.R j, y j p
  /-- Expected route assignments respect the capacities. -/
  capacity : ∀ i, ∑ j, ∑ p ∈ N.R j, (N.a i p : ℝ) * y j p ≤ (N.c i : ℝ)
  /-- An assortment is offered with probability one. -/
  total : ∀ t ∈ Finset.Icc 1 N.T, ∑ S : Finset (Fin n), h t S = 1
  /-- `h_t(S) ≥ 0`. -/
  h_nonneg : ∀ t ∈ Finset.Icc 1 N.T, ∀ S, 0 ≤ h t S
  /-- `y_jp ≥ 0`. -/
  y_nonneg : ∀ j, ∀ p ∈ N.R j, 0 ≤ y j p

/-- The objective of (8), `∑_t ∑_S ∑_j f_j φ_jt(S) h_t(S)` (p.12). -/
noncomputable def lpObjective {n m r : ℕ} (N : Network n m r) (h : ℕ → Finset (Fin n) → ℝ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 N.T, ∑ S : Finset (Fin n), ∑ j, N.f j * (N.φ t).prob S j * h t S

/-- The set of objective values of the feasible solutions of (8). -/
def lpValues {n m r : ℕ} (N : Network n m r) : Set ℝ :=
  {v | ∃ h y, LPFeasible N h y ∧ v = lpObjective N h}

/-- `Z*_LP`, the optimal objective value of (8).

Zhu, Topaloglu, manuscript of November 16, 2022, Eq. (8), p.12.

**Formalization Note** (8) is printed with `max`; this is the `sSup` of the objective values. The
milestone `FlexibleNRM.lp_feasible_bounded` states that it is attained, so it is not a junk
value. -/
noncomputable def zLP {n m r : ℕ} (N : Network n m r) : ℝ :=
  sSup (lpValues N)

end FlexibleNRM
