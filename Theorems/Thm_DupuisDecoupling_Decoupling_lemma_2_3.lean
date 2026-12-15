import Mathlib
import Definitions.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Decoupling

/-- **Lemma 2.3** (p. 17). For every `ρ^{AB} ∈ Pos(A ⊗ B)`, `H_min(A|B)_ρ ⩽ H₂(A|B)_ρ`
(published conditional min-entropy of Definition 2.10, `EReal`-valued). -/
theorem lemma_2_3 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef) :
    LeftoverQKD.minEntropy ρ ≤ H2 ρ := by sorry

end DupuisDecoupling.Decoupling

