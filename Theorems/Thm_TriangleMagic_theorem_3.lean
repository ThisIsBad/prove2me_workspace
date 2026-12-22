import Mathlib
import Definitions.Def_TriangleMagic_Protocol

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Theorem 3** (arXiv:2512.16777v2, p. 3). There is a two-qubit state `ρ` that cannot be
converted, even probabilistically, into a single-qubit magic state by stabilizer operations from
a single copy, but from which every single-qubit pure state `|φ⟩` (in particular every magic
state such as `|T⟩`) can be distilled to any accuracy given enough copies: for every `ε > 0` some
stabilizer protocol with post-selection maps `ρ^{⊗N}` to a nonzero single-qubit output whose
fidelity with `|φ⟩` is at least `1 − ε`. -/
theorem theorem_3 :
    ∃ ρ : Mat 2, IsDensity ρ ∧ ¬ Convertible ρ ∧
      ∀ φ : Ket 1, IsUnitKet φ → ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, 1 ≤ N ∧ ∃ τ : Mat 1, StabReach (tensorPowSigma ρ N) ⟨1, τ⟩ ∧ τ ≠ 0 ∧
          1 - ε ≤ ovl τ (proj φ) / τ.trace.re := by sorry

end TriangleMagic

