import Mathlib
import Definitions.Def_SymTensorNet_FewLegs

namespace SymTensorNet

universe u v w

open Matrix

/-- **Eq. (12): four legs, fusing `b` and `c` first.** For a tensor with three outgoing legs
`i = (a, α, m)`, `j = (b, β, n)`, `k = (c, γ, o)` and one incoming leg `l = (d, δ, p)`: every
family of degeneracy tensors `P̃` gives a symmetric tensor
`T_{ijkl} = Σ_f (P̃^{abcd}_f)_{α β γ δ} (Q̃^{abcd}_f)_{m n o p}`, where `f` runs over the coupled
basis labels (intermediate charge `f` of `b ⊗ c`, then `a ⊗ f → d`) and
`(Q̃^{abcd}_f)_{m n o p} = Σ_r Q^{bcf}_{n o r} Q^{afd}_{m r p}`; and every symmetric tensor is of
this form for exactly one `P̃`.

arXiv:0907.2994v2, p.3, Eq. (12).

**Formalization Note** The intermediate index `r_f` is contracted inside `Q̃^{abcd}_f`, and `P̃`
carries no intermediate degeneracy index `ζ_f`. `G` is a bare group, and each fusion step is a
channel (footnote [10]). -/
theorem eq_12 {G : Type u} [Group G] (F : FusionData.{u, v} G) {Deg : Fin 4 → Type w} [∀ s, Fintype (Deg s)] [∀ s, DecidableEq (Deg s)] (chg : (s : Fin 4) → Deg s → F.Charge) : (∀ P : (α : (s : Fin 4) → Deg s) → Lab12 F (chg 0 (α 0)) (chg 1 (α 1)) (chg 2 (α 2)) (chg 3 (α 3)) → ℂ, IsSymmetric F.toIrrepCatalogue dir4 chg (synth12 F chg P)) ∧ (∀ T : ((s : Fin 4) → LegIdx F.toIrrepCatalogue chg s) → ℂ, IsSymmetric F.toIrrepCatalogue dir4 chg T → ∃! P : (α : (s : Fin 4) → Deg s) → Lab12 F (chg 0 (α 0)) (chg 1 (α 1)) (chg 2 (α 2)) (chg 3 (α 3)) → ℂ, synth12 F chg P = T) := by sorry

end SymTensorNet

