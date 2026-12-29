import Mathlib
import Definitions.Def_GPhNGIDiffusion_OccupationCLT_Model

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The left-point Riemann sum `∑_{k < 2ⁿ} ⟨H_{t_k}, B_{t_{k+1}} − B_{t_k}⟩` of `∫₀ᵗ ⟨H_r, dB_r⟩`
on the dyadic partition `t_k = k t / 2ⁿ` of `[0, t]`. -/
noncomputable def riemannSum (H : ℝ≥0 → Ω → E d) (B : ℝ≥0 → Ω → E d) (t : ℝ≥0) (n : ℕ)
    (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n),
    inner ℝ (H (k * t / 2 ^ n) ω) (B ((k + 1) * t / 2 ^ n) ω - B (k * t / 2 ^ n) ω)

/-- `I` is the Itô integral `∫₀ᵗ ⟨H_r, dB_r⟩`: the dyadic left-point Riemann sums converge to
`I` in `L²(P)`. For integrands with continuous paths that are bounded and adapted to the
filtration of `B` (the integrands of (3.14)) this limit exists and is the Itô integral. -/
def IsItoIntegral (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (H : ℝ≥0 → Ω → E d) (t : ℝ≥0)
    (I : Ω → ℝ) : Prop :=
  Tendsto (fun n => ∫⁻ ω, ‖riemannSum H B t n ω - I ω‖ₑ ^ 2 ∂P) atTop (𝓝 0)

end GPhNGIDiffusion.OccupationCLT
