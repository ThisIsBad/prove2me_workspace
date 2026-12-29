import Mathlib

open scoped MatrixOrder
open Matrix

namespace WassChanceCvx.Supplement

/-- **The dual norm `‖x‖_* = ‖Σ^{1/2} x‖₂` of Assumption 1.**
Shen, Jiang, arXiv:2111.02486v2, Assumption 1, p.10: "(ii) the norm `‖·‖` in `d_W` is an ellipsoidal norm with regard to `Σ^{1/2}`, i.e., `‖·‖ = ‖Σ^{−1/2}(·)‖₂` (or equivalently, `‖·‖_* = ‖Σ^{1/2}(·)‖₂`)."

`ellipDualNorm Sig x = ‖Σ^{1/2} x‖₂` for `x ∈ ℝⁿ`; it is the `‖x‖_*` of Theorems 2 and 7 and
Lemma 6.

**Formalization Note.** `Σ^{1/2}` is `CFC.sqrt Sig`; `‖·‖₂` is the Euclidean norm. For `Σ ≻ 0`
this is the dual norm of `ellipNorm Sig`. -/
noncomputable def ellipDualNorm {n : ℕ} (Sig : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 (CFC.sqrt Sig *ᵥ x) : EuclideanSpace ℝ (Fin n))‖

end WassChanceCvx.Supplement
