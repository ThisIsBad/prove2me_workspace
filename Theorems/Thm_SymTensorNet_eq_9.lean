import Mathlib
import Definitions.Def_SymTensorNet_FusionData

namespace SymTensorNet

universe u v

open Matrix
open scoped Kronecker

/-- **Eq. (9): fusion data exists.** Let `C` be a catalogue of pairwise inequivalent irreps of a
group `G` that contains the trivial irrep (a charge `0` with `dim 0 = 1`, `U⁰_g = 1`), covers every
tensor product `Uᵃ ⊗ Uᵇ`, and covers every conjugate `conj(Uᵃ)`. Then `C` extends to fusion data:
for every pair `(a, b)` there are finitely many channels with Clebsch–Gordan isometries that
intertwine, are orthonormal and complete, decomposing `𝕍ᵃ ⊗ 𝕍ᵇ ≅ ⊕_c N^c_{ab} 𝕍^c`; and every
conjugate irrep is unitarily equivalent to a catalogue irrep `U^ā` (conjugation data).

arXiv:0907.2994v2, p.2, Eq. (9) and the change of basis `(Q^{abc})_{m_a n_b o_c}`; footnote [10],
p.4.

**Formalization Note** `G` is a bare group, and multiplicity freeness is not assumed: the
channels of `(a, b)` with output `c` number `N^c_{ab}`. -/
theorem eq_9 {G : Type u} [Group G] (C : IrrepCatalogue.{u, v} G) (h0 : ∃ z : C.Charge, ∃ hz : C.dim z = 1, ∀ g : G, (C.rep z g : Matrix (Fin (C.dim z)) (Fin (C.dim z)) ℂ) = 1) (hprod : ∀ a b : C.Charge, Covers C (fun g : G => (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) ⊗ₖ (C.rep b g : Matrix (Fin (C.dim b)) (Fin (C.dim b)) ℂ))) (hconj : ∀ a : C.Charge, Covers C (fun g : G => (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ).map star)) : (∃ F : FusionData.{u, v} G, F.toIrrepCatalogue = C) ∧ Nonempty (ConjData C) := by sorry

end SymTensorNet

