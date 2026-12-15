import Mathlib
import Definitions.Def_CancelFreeHessian_Formula_Graph
import Definitions.Def_CancelFreeHessian_Formula_Tree

namespace CancelFreeHessian.Formula

/-- **§4, Eq. (2)** (Chen, p. 11). For a scalar formula whose output is an operation gate, with
`C²` local functions, at any leaf variables `y`: every `F_u` is `C²`; `a(root) = 1`,
`b(root) = 0`; and for the child `c` of the operation gate `v` in slot `κ`,
`a(c) = a(v) φ_{v,κ}` and `b(c) = b(v) φ_{v,κ}² + a(v) φ_{v,κκ}`. -/
theorem eq_2 (n : ℕ) (D : Dag n) (hD : D.IsScalarFormula) (hout : D.IsOp D.out)
    (c : ℕ → ℝ) (φ : ℕ → ℝ × ℝ → ℝ) (hφ : D.LocalC2 φ) (y : ℕ × Fin 2 → ℝ) :
    (∀ u ∈ D.nodes, ContDiff ℝ 2 (D.Fnode c φ y u)) ∧
      D.adjA c φ y (.gate D.out) = 1 ∧ D.adjB c φ y (.gate D.out) = 0 ∧
      ∀ v < D.size, D.IsOp v → ∀ κ : Fin 2,
        D.adjA c φ y (D.child v κ) =
            D.adjA c φ y (.gate v) * lp1 (φ v) κ (D.childArgs c φ y v) ∧
        D.adjB c φ y (D.child v κ) =
            D.adjB c φ y (.gate v) * lp1 (φ v) κ (D.childArgs c φ y v) ^ 2 +
              D.adjA c φ y (.gate v) * lp2 (φ v) κ (D.childArgs c φ y v) := by sorry

end CancelFreeHessian.Formula

