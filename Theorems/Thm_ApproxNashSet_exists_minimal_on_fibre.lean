import Mathlib
import Definitions.Def_ApproxNashSet_Model

open scoped Pointwise

namespace ApproxNashSet

/-- **A minimal point of `PIn_i` above every fibre point.**
Feinstein–Hey–Rudloff, arXiv:2310.04176v4, proof of Lemma 4.10, p.11: "Then there is ŷ such that
(x∗−i, −x∗−i, ŷ) is minimal in PIn_i".

Let `G` be a finite set of joint strategies and `PIn_i(G) = conv{gᵢ(x) | x ∈ G} + ℝ^{mᵢ}₊`. If
`(a, −a, t) ∈ PIn_i(G)` for some `a ∈ ∏_{j≠i} ℝ^{nⱼ}` and `t ∈ ℝ`, then there is `ŷ ∈ ℝ` such that
`(a, −a, ŷ)` is a minimal element of `PIn_i(G)`.

**Formalization Note.** `G` is a `Finset` (the paper's `X̄ = {x¹, …, xˢ}`); no assumption on `f`. -/
theorem exists_minimal_on_fibre {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (f : ι → Joint n → ℝ) (i : ι) (G : Finset (Joint n)) (a : OthersStrat n i) (t : ℝ)
    (ht : ((a, -a, t) : Obj n i) ∈ PIn (g n f i) (↑G : Set (Joint n))) :
    ∃ yhat : ℝ, ((a, -a, yhat) : Obj n i) ∈ MinSet (PIn (g n f i) (↑G : Set (Joint n))) := by sorry

end ApproxNashSet

