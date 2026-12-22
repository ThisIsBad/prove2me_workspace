import Mathlib
import Definitions.Def_IIDMultiItem_TwoPoint_Model
import Definitions.Def_IIDMultiItem_TwoPoint_Flow

open scoped BigOperators

namespace IIDMultiItem.TwoPoint

/-- Corollary 2.4 (several buyers). For a DSIC, ex-post IR mechanism and a flow `lam i v` chosen
for every buyer `i` and reports `v_{-i}` (it does not depend on `v i`), with
`Φ_ij(v)` the virtual value of item `j` at type `v_i` under the flow chosen for `(i, v_{-i})`:
`Rev(M) ≤ E_v ∑_j max{0, Φ_1j(v), …, Φ_nj(v)}` (2.9), with equality if every constraint of positive
weight in every chosen flow is tight and `∑_i Φ_ij(v) x_ij(v) = max{0, max_i Φ_ij(v)}`. -/
theorem corollary_2_4 {T : Type} [Fintype T] {n m : ℕ} (Ts : TypeSpace T m) (hTs : Ts.IsPrior)
    (M : Mechanism T n m) (hM : M.Feasible) (hIC : M.DSIC_IR Ts)
    (lam : Fin n → (Fin n → T) → Flow T) (hflow : ∀ i v, (lam i v).IsFlow Ts)
    (hothers : ∀ i v t, lam i (Function.update v i t) = lam i v) :
    let Φ : (Fin n → T) → Fin n → Fin m → ℝ := fun v i j => (lam i v).virtualValue Ts (v i) j
    M.Rev Ts ≤ ∑ v : Fin n → T, (∏ i, Ts.pmf (v i)) * ∑ j, posMax (fun i => Φ v i j) ∧
    ((∀ i v, M.TightOn Ts i v (lam i v)) →
      (∀ v j, ∑ i, Φ v i j * M.x v i j = posMax (fun i => Φ v i j)) →
      M.Rev Ts = ∑ v : Fin n → T, (∏ i, Ts.pmf (v i)) * ∑ j, posMax (fun i => Φ v i j)) := by sorry

end IIDMultiItem.TwoPoint

