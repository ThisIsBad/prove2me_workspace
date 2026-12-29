import Mathlib
import Definitions.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
import Definitions.Def_GPhNGIDiffusion_OccupationCLT_Jacobian
import Definitions.Def_GPhNGIDiffusion_OccupationCLT_Ito
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT

/-- Lemma 3.6, p. 15. With `I^{ε,x}_u(t) = (1/t)∫₀ᵗ⟨σ⁻¹J^{ε,x}_r u, dB_r⟩` and
`I^x_u(t) = (1/t)∫₀ᵗ⟨σ⁻¹J^x_r u, dB_r⟩` (3.14), `J_r = J_{0,r}`: for every `m ≥ 2` there is `C`
with `E|I^{ε,x}_u(t)|^m, E|I^x_u(t)|^m ≤ C|u|^m t^{−m/2} e^{mC_op t}` for all `x, u`, `t > 0`,
`ε ∈ (0, 1)` (3.15), and `E|I^{ε,x}_u(t) − I^x_u(t)|^m → 0` as `ε → 0` (3.16). -/
theorem lemma_3_6 {d : ℕ} (M : Model d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X)
    (Xε : ℝ → E d → ℝ≥0 → Ω → E d)
    (hXε : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, IsSolution (M.gEps ε) M.σ B (Xε ε))
    (Jε : ℝ → E d → ℝ≥0 → ℝ≥0 → Ω → (E d →L[ℝ] E d))
    (hJε : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x ω,
      IsPropagator (fun r => M.gradEps ε (Xε ε x r ω)) (fun s t => Jε ε x s t ω))
    (J : E d → ℝ≥0 → ℝ≥0 → Ω → (E d →L[ℝ] E d))
    (hJ : ∀ x ω, IsPropagator (fun r => M.gradTilde (X x r ω)) (fun s t => J x s t ω)) :
    (∀ m : ℝ, 2 ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ (x u : E d) (t : ℝ≥0), 0 < t →
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ I : Ω → ℝ,
        IsItoIntegral P B (fun r ω => mat M.σ⁻¹ (Jε ε x 0 r ω u)) t I →
        ∫⁻ ω, ‖(t : ℝ)⁻¹ * I ω‖ₑ ^ m ∂P
          ≤ ENNReal.ofReal (C * ‖u‖ ^ m / (t : ℝ) ^ (m / 2) * Real.exp (m * M.Cop * t))) ∧
      (∀ I : Ω → ℝ,
        IsItoIntegral P B (fun r ω => mat M.σ⁻¹ (J x 0 r ω u)) t I →
        ∫⁻ ω, ‖(t : ℝ)⁻¹ * I ω‖ₑ ^ m ∂P
          ≤ ENNReal.ofReal (C * ‖u‖ ^ m / (t : ℝ) ^ (m / 2) * Real.exp (m * M.Cop * t)))) ∧
    (∀ m : ℝ, 2 ≤ m → ∀ (x u : E d) (t : ℝ≥0), 0 < t →
      ∀ (Iε : ℝ → Ω → ℝ) (I : Ω → ℝ),
        (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          IsItoIntegral P B (fun r ω => mat M.σ⁻¹ (Jε ε x 0 r ω u)) t (Iε ε)) →
        IsItoIntegral P B (fun r ω => mat M.σ⁻¹ (J x 0 r ω u)) t I →
        Tendsto (fun ε : ℝ => ∫⁻ ω, ‖(t : ℝ)⁻¹ * Iε ε ω - (t : ℝ)⁻¹ * I ω‖ₑ ^ m ∂P)
          (𝓝[>] 0) (𝓝 0)) := by sorry

end GPhNGIDiffusion.OccupationCLT

