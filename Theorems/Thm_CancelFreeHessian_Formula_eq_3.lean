import Mathlib
import Definitions.Def_CancelFreeHessian_Formula_Graph
import Definitions.Def_CancelFreeHessian_Formula_Tree

namespace CancelFreeHessian.Formula

/-- **§4, Eq. (3)** (Chen, p. 11). For a scalar formula whose output is an operation gate, with
`C²` local functions, at any leaf variables `y` and for input leaves: `d(u, ℓ) = ∂u/∂y_ℓ` for
every node `u` above `ℓ`; `∂²g/∂y_ℓ² = b(ℓ)`; and if `ℓ` lies below the slot-1 child `c` and `ℓ'`
below the slot-2 child `c'` of `w` (so `w` is their lowest common ancestor),
`∂²g/∂y_ℓ ∂y_ℓ' = K(w) d(c, ℓ) d(c', ℓ')` with `K(w) = b(w) φ_{w,1} φ_{w,2} + a(w) φ_{w,12}`. -/
theorem eq_3 (n : ℕ) (D : Dag n) (hD : D.IsScalarFormula) (hout : D.IsOp D.out)
    (c : ℕ → ℝ) (φ : ℕ → ℝ × ℝ → ℝ) (hφ : D.LocalC2 φ) (y : ℕ × Fin 2 → ℝ) :
    (∀ (i : Fin n), ∀ ℓ ∈ D.leavesOf i, ∀ u ∈ D.nodes, D.Below (.leaf ℓ) u →
        pd (fun y' => D.nodeVal c φ y' Dag.noOv u) ℓ y = D.dpath c φ y u (.leaf ℓ)) ∧
      (∀ (i : Fin n), ∀ ℓ ∈ D.leavesOf i,
        pd (pd (D.gfun c φ) ℓ) ℓ y = D.adjB c φ y (.leaf ℓ)) ∧
      ∀ (i i' : Fin n), ∀ ℓ ∈ D.leavesOf i, ∀ ℓ' ∈ D.leavesOf i', ∀ w < D.size, D.IsOp w →
        D.Below (.leaf ℓ) (D.child w 0) → D.Below (.leaf ℓ') (D.child w 1) →
          pd (pd (D.gfun c φ) ℓ) ℓ' y =
            D.Kfac c φ y w * D.dpath c φ y (D.child w 0) (.leaf ℓ) *
              D.dpath c φ y (D.child w 1) (.leaf ℓ') := by sorry

end CancelFreeHessian.Formula

