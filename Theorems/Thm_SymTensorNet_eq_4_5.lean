import Mathlib
import Definitions.Def_SymTensorNet_IrrepCatalogue

namespace SymTensorNet

universe u v

open Matrix

/-- **Eqs. (4)–(5): the space of one site decomposes into irreps.** Let `U : G → U(N)` be a unitary
matrix representation of a group `G` on `𝕍 = ℂᴺ`, and let `C` be a catalogue of pairwise
inequivalent irreps that covers `U` (every irrep occurring in `U` is equivalent to a member of
`C`). Then there are a finite set `D` of degeneracy labels, a charge `chg α` for each label, and a
unitary change of basis `V` from `ℂᴺ` to `⊕_α 𝕍^{chg α}` in which
`U_g = ⊕_α U^{chg α}_g`, i.e. `U_g = ⊕_a (𝕀ᵃ ⊗ Uᵃ_g)` with `d_a = #{α | chg α = a}`.

arXiv:0907.2994v2, p.2, Eqs. (4)–(5).

**Formalization Note** `G` is a bare group: the paper's compact, completely reducible group is an
instance (unitarity alone gives complete reducibility in finite dimension). The catalogue is part
of the data, and "covers" is the condition that the irreps of `𝕍` are labelled by its charges. -/
theorem eq_4_5 {G : Type u} [Group G] (C : IrrepCatalogue.{u, v} G) {N : ℕ} (U : G →* Matrix.unitaryGroup (Fin N) ℂ) (hC : Covers C (fun g => (U g : Matrix (Fin N) (Fin N) ℂ))) : ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (chg : D → C.Charge) (V : Matrix (Fin N) (Σ α : D, Fin (C.dim (chg α))) ℂ), V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧ ∀ g : G, Vᴴ * (U g : Matrix (Fin N) (Fin N) ℂ) * V = Matrix.blockDiagonal' (fun α : D => (C.rep (chg α) g : Matrix (Fin (C.dim (chg α))) (Fin (C.dim (chg α))) ℂ)) := by sorry

end SymTensorNet

