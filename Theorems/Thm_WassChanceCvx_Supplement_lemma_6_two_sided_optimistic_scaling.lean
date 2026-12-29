import Mathlib
import Definitions.Def_JointMixND_QuadOT_Supplement_Elliptical
import Definitions.Def_WassChanceCvx_Supplement_twoSidedOptimisticSet
import Definitions.Def_WassChanceCvx_Supplement_primitiveOptimisticSet
import Definitions.Def_WassChanceCvx_Supplement_ellipDualNorm
import Definitions.Def_WassChanceCvx_Supplement_refLaw0

open MeasureTheory

namespace WassChanceCvx.Supplement

/-- **Lemma 6 (projection of `𝒳^o_T` onto the primitive set `𝒳^o_{T₀}`).**
Shen, Jiang, arXiv:2111.02486v2, Lemma 6, p.21: "Suppose that Assumption 1 holds and `ϵ ∈ (0, 1/2)`. Then, for any `x ≠ 0`,
`(x, ℓ, u) ∈ 𝒳^o_T` if and only if `(ℓ/‖x‖_*, u/‖x‖_*) ∈ 𝒳^o_{T₀}`."

**Formalization Note.** `ℝⁿ` is `Fin n → ℝ` with `n ≥ 1` (`NeZero n`, needed for `e₁` in `ℙ₀`). Assumption 1(i), "`ℙ` is
`E_n(0, Σ, ϕ)` with `Σ ≻ 0`", is the published `JointMixND.QuadOT.Supplement.IsElliptical ψ 0 Sig P`
(characteristic function `t ↦ ψ(tᵀΣt)`, which is Definition 3 with `µ = 0`; it includes
`IsProbabilityMeasure P`) together with `Sig.PosDef`. Assumption 1(ii) is built into the ball
`ellipBall Sig δ P` (transport cost `‖Σ^{−1/2}(ξ − ξ′)‖₂`) and the dual norm
`‖x‖_* = ellipDualNorm Sig x = ‖Σ^{1/2}x‖₂`. `𝒳^o_{T₀} = primitiveOptimisticSet (refLaw0 Sig P) δ ϵ`, whose
ball `𝒫₀` has "the same radius `δ` as in `𝒫`" (p.21); `δ > 0` is the paper's standing assumption on
the radius (p.3). -/
theorem lemma_6_two_sided_optimistic_scaling
    {n : ℕ} [NeZero n] (Sig : Matrix (Fin n) (Fin n) ℝ) (hSig : Sig.PosDef) (ψ : ℝ → ℝ)
    (P : Measure (Fin n → ℝ)) (hell : JointMixND.QuadOT.Supplement.IsElliptical ψ 0 Sig P)
    (ϵ δ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1 / 2) (hδ : 0 < δ)
    (x : Fin n → ℝ) (hx : x ≠ 0) (ℓ u : ℝ) :
    (x, ℓ, u) ∈ twoSidedOptimisticSet Sig P δ ϵ ↔
      (ℓ / ellipDualNorm Sig x, u / ellipDualNorm Sig x) ∈
        primitiveOptimisticSet (refLaw0 Sig P) δ ϵ := by sorry

end WassChanceCvx.Supplement

