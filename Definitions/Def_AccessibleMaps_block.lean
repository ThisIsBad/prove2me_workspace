import Mathlib
import Definitions.Def_AccessibleMaps_inject

namespace AccessibleMaps

variable {a H : Type*} [Fintype a] [DecidableEq a] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The block `T_{ij} = (⟨i| ⊗ 𝟙) T (|j⟩ ⊗ 𝟙)` of an operator `T` on the composite space, an
operator on `H`: inject into block `j`, apply `T`, read off block `i`.

Carteret, Terno & Życzkowski, arXiv:quant-ph/0512167v3, §I, p.1 (PDF p.1).

**Formalization Note.** Row index first, column index second, as for a matrix: the blocks of
`σ ⊗ ω` are `σ i j • ω` (`AccessibleMaps.tensorOp`). -/
noncomputable def block (T : Composite a H →L[ℂ] Composite a H) (i j : a) : H →L[ℂ] H :=
  PiLp.proj 2 (fun _ : a => H) i ∘L T ∘L inject j

end AccessibleMaps
