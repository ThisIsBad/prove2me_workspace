import Mathlib
import Definitions.Def_TriangleMagic_Basic

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Lemma 4** (arXiv:2512.16777v2, p. 15). `α = min_ψ max_{ρ ∈ Stab} ⟨ψ|ρ|ψ⟩ ≥ 3/(d + 2)`: every
`n`-qubit pure state `ψ` (`d = 2ⁿ`) has fidelity at least `3/(d + 2)` with some stabilizer pure
state. -/
theorem lemma_4 (n : ℕ) (hn : 1 ≤ n) (ψ : Ket n) (hψ : IsUnitKet ψ) :
    ∃ φ : Ket n, IsStabilizerState φ ∧ 3 / ((2 : ℝ) ^ n + 2) ≤ ovl (proj ψ) (proj φ) := by sorry

end TriangleMagic

