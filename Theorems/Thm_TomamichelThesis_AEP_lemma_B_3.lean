import Mathlib
import Definitions.Def_TomamichelThesis_AEP_Basic
import Definitions.Def_TomamichelThesis_AEP_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Filter Topology

namespace TomamichelThesis.AEP

/-- **Lemma B.3** (Tomamichel, arXiv:1203.2142v2, p. 161, PDF 167). Let `α ≥ β ≥ 0` and let
`ρ ∈ S=(H)`, `σ ∈ P(H)` with `supp{ρ} ⊆ supp{σ}`. Then `S_α(ρ‖σ) ≤ S_β(ρ‖σ)`. -/
theorem lemma_B_3 {ι : Type} [Fintype ι] [DecidableEq ι]
    (α β : ℝ) (hβ : 0 ≤ β) (hβα : β ≤ α)
    (ρ σ : Matrix ι ι ℂ) (hρ : TomamichelThesis.PurDist.IsNormalized ρ) (hσ : σ.PosSemidef) (hsupp : SuppLE ρ σ) :
    renyi α ρ σ ≤ renyi β ρ σ := by sorry

end TomamichelThesis.AEP

