import Mathlib
import Definitions.Def_ParallelLpSCO_EpochDA_Basics

open MeasureTheory

namespace ParallelLpSCO.EpochDA

/-- Lemma 1 (p. 7). For the p-GREG estimator of radius `ρ` anchored at `x̄`, with
`ξ ∼ GG_p(0, ρ²)` and an independent oracle draw `u`, for an estimator `g` whose mean
`E[g(z)]` exists and is a subgradient of `f` at every `z`: (i) it is integrable and its mean is the
gradient of `f̂_{ρ,p}` at `x`; (ii) if `E‖g(z)‖_q^q ≤ G^q` for all `z` and `x ∈ B_p(x̄, ρ)`, its
`q`-th moment is at most `3G^q`. -/
theorem lemma_1 (p : ℝ) (hp : 2 ≤ p) (d : ℕ) (f : Vec d → ℝ) (hf : ConvexOn ℝ Set.univ f)
    (g : Oracle d) (hgm : Measurable (Function.uncurry g)) (hgi : ∀ z, Integrable (g z))
    (hg : ∀ z, IsSubgrad f z (∫ u, g z u))
    (ρ : ℝ) (hρ : 0 < ρ) (xbar x : Vec d) :
    let μ : Measure (Vec d × unitInterval) := (ggLaw d p ρ).prod (volume : Measure unitInterval)
    let est : Vec d × unitInterval → Vec d := fun ξu => pgreg p ρ xbar x ξu.1 (g (xbar + ξu.1) ξu.2)
    (Integrable est μ ∧
      HasFDerivAt (fHat p ρ f)
        (∑ i, (∫ ξu, est ξu ∂μ) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)
        x) ∧
    (∀ G : ℝ, 0 ≤ G → (∀ z, qMoment p g z ≤ ENNReal.ofReal (G ^ conjExp p)) →
      x ∈ lpBall p xbar ρ →
      ∫⁻ ξu, ENNReal.ofReal (lpNorm (conjExp p) (est ξu) ^ conjExp p) ∂μ ≤
        ENNReal.ofReal (3 * G ^ conjExp p)) := by sorry

end ParallelLpSCO.EpochDA

