import Mathlib
import Definitions.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
import Definitions.Def_GPhNGIDiffusion_OccupationCLT_Jacobian
import Definitions.Def_GPhNGIDiffusion_OccupationCLT_Ito
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT

/-- Lemma 3.3, p. 13 (Bismut–Elworthy–Li type formula). Let `ψ ∈ C¹(ℝᵈ, ℝ)` with
`∥∇ψ∥_∞ < ∞`. For every `t > 0` and `x, u ∈ ℝᵈ`, the directional derivative of
`y ↦ E[ψ(X^y_t)]` at `x` in direction `u` exists and equals `E[ψ(X^x_t) I^x_u(t)]`, where
`I^x_u(t) = (1/t)∫₀ᵗ⟨σ⁻¹J^x_r u, dB_r⟩` (3.14) and `J^x` is the propagator of
`∂ₜJ = ∇g̃(X^x_t)J`. -/
theorem lemma_3_3 {d : ℕ} (M : Model d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X)
    (J : E d → ℝ≥0 → ℝ≥0 → Ω → (E d →L[ℝ] E d))
    (hJ : ∀ x ω, IsPropagator (fun r => M.gradTilde (X x r ω)) (fun s t => J x s t ω))
    (ψ : E d → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψ' : ∃ K : ℝ, ∀ y, ‖fderiv ℝ ψ y‖ ≤ K)
    (t : ℝ≥0) (ht : 0 < t) (x u : E d) (I : Ω → ℝ)
    (hI : IsItoIntegral P B (fun r ω => mat M.σ⁻¹ (J x 0 r ω u)) t I) :
    HasLineDerivAt ℝ (fun y => ∫ ω, ψ (X y t ω) ∂P)
      (∫ ω, ψ (X x t ω) * ((t : ℝ)⁻¹ * I ω) ∂P) x u := by sorry

end GPhNGIDiffusion.OccupationCLT

