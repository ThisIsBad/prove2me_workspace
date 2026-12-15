import Mathlib
import Definitions.Def_LPCommunity_MinBisect_Setting

open Finset
open scoped Classical

namespace LPCommunity.LPRecovery

/-! §3 of Del Pia, Khajavirad, Kunisky, *Linear Programming and Community Detection*
(arXiv:2006.03213v2): the cut vector, the metric relaxation (LP-P) with constraints (1)–(3)
(pp. 6–7), and LP recovery. Bisections, `sameSide` and the degrees inside and across the planted
bisection (§2, pp. 3–4) come from `LPCommunity.MinBisect`. Vertices are `Fin n` (the paper's
{1,…,n}, shifted to 0-based). -/

/-- The cut vector of the partition `V1, V1ᶜ` (p. 6): `x_ij = 0` on the same side, `1` across. -/
noncomputable def cutVec {n : ℕ} (V1 : Finset (Fin n)) : Fin n → Fin n → ℝ :=
  fun i j => if LPCommunity.MinBisect.sameSide V1 i j then 0 else 1

/-- Feasibility for (LP-P) (p. 7). A point of `ℝ^(n choose 2)` is encoded as a symmetric array with
zero diagonal (`x_ji := x_ij`, p. 6). Constraints:
(1) `x_ij ≤ x_ik + x_jk` for distinct `i, j, k` with `i < j`;
(2) `x_ij + x_ik + x_jk ≤ 2` for `i < j < k`;
(3) `∑_{i<j} x_ij = n²/4`. -/
def LPFeasible (n : ℕ) (x : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, x i j = x j i) ∧ (∀ i, x i i = 0) ∧
  (∀ i j k, i < j → k ≠ i → k ≠ j → x i j ≤ x i k + x j k) ∧
  (∀ i j k, i < j → j < k → x i j + x i k + x j k ≤ 2) ∧
  (∑ i, ∑ j, if i < j then x i j else 0) = (n : ℝ) ^ 2 / 4

/-- The objective of (LP-P): `∑_{i<j} a_ij x_ij`, with `a_ij = 1` iff `(i, j) ∈ E`. -/
noncomputable def lpObj {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j ∧ G.Adj i j then x i j else 0

/-- `x` is an optimal solution of (LP-P). -/
def LPOptimal {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Fin n → ℝ) : Prop :=
  LPFeasible n x ∧ ∀ y, LPFeasible n y → lpObj G x ≤ lpObj G y

/-- (LP-P) recovers the planted bisection `V1`: its unique optimal solution is the cut vector of `V1`. -/
def LPRecovers {n : ℕ} (G : SimpleGraph (Fin n)) (V1 : Finset (Fin n)) : Prop :=
  LPOptimal G (cutVec V1) ∧ ∀ y, LPOptimal G y → y = cutVec V1

end LPCommunity.LPRecovery
