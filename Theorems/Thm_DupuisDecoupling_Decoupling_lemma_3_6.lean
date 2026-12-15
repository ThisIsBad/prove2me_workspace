import Mathlib
import Definitions.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Decoupling

/-- **Lemma 3.6** (p. 37). For any `M ∈ L(A)` and positive definite `σ ∈ Pos(A)`,
`‖M‖₁ ⩽ √(Tr[σ] Tr[σ^{−1/4} M σ^{−1/2} M† σ^{−1/4}])` (3.20); if `M` is Hermitian,
`‖M‖₁ ⩽ √(Tr[σ] Tr[(σ^{−1/4} M σ^{−1/4})²])` (3.21). -/
theorem lemma_3_6 {A : Type} [Fintype A] [DecidableEq A] (M σ : Matrix A A ℂ) (hσ : σ.PosDef) :
    WildeQIT.traceNorm M ≤ Real.sqrt (σ.trace.re *
        (rpowM σ (-1 / 4) * M * rpowM σ (-1 / 2) * Mᴴ * rpowM σ (-1 / 4)).trace.re) ∧
      (M.IsHermitian → WildeQIT.traceNorm M ≤ Real.sqrt (σ.trace.re *
        ((rpowM σ (-1 / 4) * M * rpowM σ (-1 / 4)) ^ 2).trace.re)) := by sorry

end DupuisDecoupling.Decoupling

