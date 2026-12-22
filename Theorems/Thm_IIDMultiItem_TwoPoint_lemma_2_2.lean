import Mathlib
import Definitions.Def_IIDMultiItem_TwoPoint_Model
import Definitions.Def_IIDMultiItem_TwoPoint_Flow

open scoped BigOperators

namespace IIDMultiItem.TwoPoint

/-- Lemma 2.2 (weak duality). For a flow `λ` with virtual values `Φ`, every mechanism `M`, buyer
`i` and reports `v_{-i}` satisfy the identity (2.7); if `M` is DSIC and ex-post IR, then (2.5)
holds, with equality iff every constraint of positive weight is tight. -/
theorem lemma_2_2 {T : Type} [Fintype T] {n m : ℕ} (Ts : TypeSpace T m) (hTs : Ts.IsPrior)
    (lam : Flow T) (hlam : lam.IsFlow Ts) (M : Mechanism T n m) (hM : M.Feasible)
    (i : Fin n) (v : Fin n → T) :
    let x : T → Fin m → ℝ := fun t => M.x (Function.update v i t) i
    let s : T → ℝ := fun t => M.s (Function.update v i t) i
    let u : T → ℝ := M.util Ts i v
    ((∑ t, Ts.pmf t * ∑ j, lam.virtualValue Ts t j * x t j) - ∑ t, Ts.pmf t * s t =
        (∑ t', ∑ t, lam.ic t' t * (u t' - u t - ∑ j, (Ts.val t' j - Ts.val t j) * x t j)) +
          ∑ t, lam.ir t * u t) ∧
    (M.DSIC_IR Ts →
      (∑ t, Ts.pmf t * s t ≤ ∑ t, Ts.pmf t * ∑ j, lam.virtualValue Ts t j * x t j) ∧
      ((∑ t, Ts.pmf t * s t = ∑ t, Ts.pmf t * ∑ j, lam.virtualValue Ts t j * x t j) ↔
        M.TightOn Ts i v lam)) := by sorry

end IIDMultiItem.TwoPoint

