import Mathlib

open scoped MatrixOrder
open Matrix

namespace WassChanceCvx.Supplement

/-- **The ellipsoidal norm `‖v‖ = ‖Σ^{−1/2} v‖₂` of Assumption 1.**
Shen, Jiang, arXiv:2111.02486v2, Assumption 1, p.10: "(ii) the norm `‖·‖` in `d_W` is an ellipsoidal norm with regard to `Σ^{1/2}`, i.e., `‖·‖ = ‖Σ^{−1/2}(·)‖₂` (or equivalently, `‖·‖_* = ‖Σ^{1/2}(·)‖₂`)."

`ellipNorm Sig v = ‖Σ^{−1/2} v‖₂` for `v ∈ ℝⁿ`.

**Formalization Note.** `Σ^{1/2}` is the positive semidefinite square root `CFC.sqrt Sig` (the
continuous functional calculus on matrices, `MatrixOrder`), and `Σ^{−1/2}` its matrix inverse.
`‖·‖₂` is the Euclidean norm (`EuclideanSpace ℝ (Fin n)`). The statements assume `Σ` positive
definite. -/
noncomputable def ellipNorm {n : ℕ} (Sig : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 ((CFC.sqrt Sig)⁻¹ *ᵥ v) : EuclideanSpace ℝ (Fin n))‖

end WassChanceCvx.Supplement
