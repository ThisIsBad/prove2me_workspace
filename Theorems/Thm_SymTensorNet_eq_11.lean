import Mathlib
import Definitions.Def_SymTensorNet_FewLegs

namespace SymTensorNet

universe u v w

open Matrix

/-- **Eq. (11): four legs, fusing `a` and `b` first.** For a tensor with three outgoing legs
`i = (a, α, m)`, `j = (b, β, n)`, `k = (c, γ, o)` and one incoming leg `l = (d, δ, p)`: every
family of degeneracy tensors `P` gives a symmetric tensor
`T_{ijkl} = Σ_e (P^{abcd}_e)_{α β γ δ} (Q^{abcd}_e)_{m n o p}`, where `e` runs over the coupled
basis labels (intermediate charge `e` of `a ⊗ b`, then `e ⊗ c → d`) and
`(Q^{abcd}_e)_{m n o p} = Σ_q Q^{abe}_{m n q} Q^{ecd}_{q o p}`; and every symmetric tensor is of
this form for exactly one `P`.

arXiv:0907.2994v2, p.3, Eq. (11).

**Formalization Note** The intermediate index `q_e` is contracted inside `Q^{abcd}_e`, and `P`
carries no intermediate degeneracy index `ϵ_e`. `G` is a bare group, and each fusion step is a
channel (footnote [10]). -/
theorem eq_11 {G : Type u} [Group G] (F : FusionData.{u, v} G) {Deg : Fin 4 → Type w} [∀ s, Fintype (Deg s)] [∀ s, DecidableEq (Deg s)] (chg : (s : Fin 4) → Deg s → F.Charge) : (∀ P : (α : (s : Fin 4) → Deg s) → Lab11 F (chg 0 (α 0)) (chg 1 (α 1)) (chg 2 (α 2)) (chg 3 (α 3)) → ℂ, IsSymmetric F.toIrrepCatalogue dir4 chg (synth11 F chg P)) ∧ (∀ T : ((s : Fin 4) → LegIdx F.toIrrepCatalogue chg s) → ℂ, IsSymmetric F.toIrrepCatalogue dir4 chg T → ∃! P : (α : (s : Fin 4) → Deg s) → Lab11 F (chg 0 (α 0)) (chg 1 (α 1)) (chg 2 (α 2)) (chg 3 (α 3)) → ℂ, synth11 F chg P = T) := by sorry

end SymTensorNet

