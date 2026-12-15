import Mathlib
import Definitions.Def_QAlgorithms_Defs_Channel

open QAlgorithms
open scoped ComplexOrder

namespace KingDiagonal

/-- King, *An application of a matrix inequality in quantum information theory*,
arXiv:quant-ph/0412046v1, Definition 3, eq. (6), p.3 (with the Hadamard product (5), p.3):
the map `Φ : M_n → M_n` is *diagonal* if there is a positive semidefinite matrix `C` with
`Φ(ρ) = C ∗ ρ` for every `ρ`, where `(C ∗ ρ)_{ij} = C_{ij} ρ_{ij}` is the Hadamard product.

**Formalization Note.** The index set `n` is an arbitrary finite type (possibly empty), not
`Fin n`. The identity is required on every matrix `ρ`, not only on states, which is the page's
`Φ(ρ) = C ∗ ρ`. Definition 3 calls `Φ` a CP map; complete positivity is not added as a separate
clause because every map `ρ ↦ C ∗ ρ` with `C ⪰ 0` is completely positive (Schur product
theorem), so the clause would exclude nothing. Trace preservation is not assumed (p.3). -/
def IsDiagonalMap {n : Type*} [Fintype n] (Φ : Superop n n) : Prop :=
  ∃ C : Matrix n n ℂ, C.PosSemidef ∧ ∀ ρ : Matrix n n ℂ, Φ ρ = Matrix.hadamard C ρ

end KingDiagonal
