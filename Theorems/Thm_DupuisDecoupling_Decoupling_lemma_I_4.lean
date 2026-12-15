import Mathlib
import Definitions.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Decoupling

/-- **Lemma I.4** (p. xv). For normalized vectors `|ψ⟩, |φ⟩ ∈ A`,
`‖ψ − φ‖₁ ⩽ 2 ‖|ψ⟩ − |φ⟩‖₂`. -/
theorem lemma_I_4 {A : Type} [Fintype A] [DecidableEq A] (ψ φ : A → ℂ)
    (hψ : vecNorm ψ = 1) (hφ : vecNorm φ = 1) :
    WildeQIT.traceNorm (proj ψ - proj φ) ≤ 2 * vecNorm (ψ - φ) := by sorry

end DupuisDecoupling.Decoupling

