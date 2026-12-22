import Mathlib
import Definitions.Def_TriangleMagic_TriangleCriterion

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Lemma 3** (arXiv:2512.16777v2, p. 10). An `n`-qubit state `ρ` is detected by the Triangle
Criterion if and only if `Tr(W_U ρ) < 0` for some Clifford unitary `U`, where
`W_U = U((|+⟩⟨+| + |+i⟩⟨+i| − |0⟩⟨0|) ⊗ |0^{n−1}⟩⟨0^{n−1}|)U†` (Eq. (B1)). -/
theorem lemma_3 {n : ℕ} [NeZero n] (ρ : Mat n) (hρ : IsDensity ρ) :
    TriangleDetected ρ ↔ ∃ U : Mat n, IsClifford U ∧ ovl (witnessU U) ρ < 0 := by sorry

end TriangleMagic

