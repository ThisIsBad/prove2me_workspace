import Mathlib
import Definitions.Def_SymTensorNet_StructuralTensor

namespace SymTensorNet

universe u v w z

open Matrix

/-- **Eq. (15): every symmetric tensor decomposes uniquely into degeneracy tensors and structural
tensors along any trivalent tree, and two trees are related by a unitary fixed by the symmetry.**

For every group `G`, every catalogue of irreps with fusion data `F` and conjugation data `K`, every
finite set of legs `S` with directions `dir` and root leg `r`:
1. for every tree `τ` valid for `r` and all degeneracy spaces, every degeneracy family `P` gives a
   symmetric tensor `synth P`, and every symmetric tensor `T` equals `synth P` for exactly one `P`;
2. for all trees `τ, τ̃` valid for `r` there are unitary matrices `F(a)` (rows `L(τ, r, a)`, columns
   `L(τ̃, r, a)`), chosen before any degeneracy space or tensor, with
   `Q̃(a, ℓ̃) = Σ_ℓ F(a)_{ℓ ℓ̃} Q(a, ℓ)`, and such that `synth_τ P = synth_τ̃ P̃` forces
   `P̃(α, ℓ̃) = Σ_ℓ conj(F(a)_{ℓ ℓ̃}) P(α, ℓ)`.

arXiv:0907.2994v2, Eq. (15), p.3, with the sentences after it ("The degeneracy tensors … contain
all the degrees of freedom of T, whereas the structural tensors … are completely determined by the
symmetry … A different choice of tree will produce different sets of tensors P̃ and Q̃, related to P
and Q by F-moves").

**Formalization Note** `G` is a bare group (compactness is dropped) and fusion is through channels
(multiplicity freeness is dropped, footnote [10]). Incoming legs enter the tree through the
conjugation unitaries `J` of `K`; with an incoming root and outgoing other legs `J` does not
appear. The intermediate index `q_e` is contracted inside `Q` and no intermediate degeneracy index
`ϵ_e` is carried by `P`. -/
theorem eq_15 {G : Type u} [Group G] (F : FusionData.{u, v} G) (K : ConjData F.toIrrepCatalogue) {S : Type w} [Fintype S] [DecidableEq S] (dir : S → Dir) (r : S) : (∀ τ : Tree S, IsValidTree τ r → ∀ {Deg : S → Type z} [∀ s, Fintype (Deg s)] [∀ s, DecidableEq (Deg s)] (chg : (s : S) → Deg s → F.Charge), (∀ P : (α : (s : S) → Deg s) → AdmLab F K dir τ r (fun s => chg s (α s)) → ℂ, IsSymmetric F.toIrrepCatalogue dir chg (synth F K dir τ r chg P)) ∧ (∀ T : ((s : S) → LegIdx F.toIrrepCatalogue chg s) → ℂ, IsSymmetric F.toIrrepCatalogue dir chg T → ∃! P : (α : (s : S) → Deg s) → AdmLab F K dir τ r (fun s => chg s (α s)) → ℂ, synth F K dir τ r chg P = T)) ∧ (∀ τ τ' : Tree S, IsValidTree τ r → IsValidTree τ' r → ∃ Fm : (a : S → F.Charge) → Matrix (AdmLab F K dir τ r a) (AdmLab F K dir τ' r a) ℂ, (∀ a, Fm a * (Fm a)ᴴ = 1 ∧ (Fm a)ᴴ * Fm a = 1) ∧ (∀ (a : S → F.Charge) (ℓ' : AdmLab F K dir τ' r a) (m : (s : S) → Fin (F.dim (a s))), structQ F K dir τ' r a ℓ' m = ∑ ℓ : AdmLab F K dir τ r a, Fm a ℓ ℓ' * structQ F K dir τ r a ℓ m) ∧ (∀ {Deg : S → Type z} [∀ s, Fintype (Deg s)] [∀ s, DecidableEq (Deg s)] (chg : (s : S) → Deg s → F.Charge) (P : (α : (s : S) → Deg s) → AdmLab F K dir τ r (fun s => chg s (α s)) → ℂ) (P' : (α : (s : S) → Deg s) → AdmLab F K dir τ' r (fun s => chg s (α s)) → ℂ), synth F K dir τ r chg P = synth F K dir τ' r chg P' → ∀ (α : (s : S) → Deg s) (ℓ' : AdmLab F K dir τ' r (fun s => chg s (α s))), P' α ℓ' = ∑ ℓ : AdmLab F K dir τ r (fun s => chg s (α s)), star (Fm (fun s => chg s (α s)) ℓ ℓ') * P α ℓ)) := by sorry

end SymTensorNet

