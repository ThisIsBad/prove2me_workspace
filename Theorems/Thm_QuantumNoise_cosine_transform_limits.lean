import Mathlib
import Definitions.Def_QuantumNoise_Detector
import Definitions.Def_QuantumNoise_Sbar
import Definitions.Def_QuantumNoise_chiTilde
import Definitions.Def_QuantumNoise_cosPairing

open Filter Topology

namespace QuantumNoise

/-- **Eqs. (4.15a)–(4.15c)** (Clerk et al., arXiv:0810.4729v2, Sec. IV.A.3, p.23; printed p.23 =
PDF p.23). Let `Â = √(2/T) ∫_{−T/2}^{T/2} dt cos(ωt + δ) Î(t)` and
`B̂ = √(2/T) ∫_{−T/2}^{T/2} dt cos(ωt) F̂(t)` (4.14). In the limit `T → ∞`, at any frequency
`ω ≠ 0` and for every phase `δ`:
`(ΔA)² → S̄II[ω]`, `(ΔB)² → S̄FF[ω]`, `⟨{Â, B̂}⟩ → 2 Re e^{iδ} S̄IF[ω]`, and
`⟨[Â, B̂]⟩ → ∫_{−∞}^{+∞} dt cos(ωt + δ) ⟨[Î(t), F̂(0)]⟩ = iħ Re[e^{iδ}(χIF[ω] − (χFI[ω])*)]`.

**Formalization Note** The second moments of `Â`, `B̂` are the double integrals `cosPairing`
(`⟨ÂÂ⟩ = cosPairing I I ω δ δ T`, `⟨B̂B̂⟩ = cosPairing F F ω 0 0 T`, `⟨ÂB̂⟩ = cosPairing I F ω δ 0 T`,
`⟨B̂Â⟩ = cosPairing F I ω 0 δ T`); the paper's "in the limit `T → ∞` we find" is
`Tendsto … atTop`. The last equality of (4.15c) is exact and is the fifth conjunct.
`χIF − (χFI)*` is `chiTilde`. -/
theorem cosine_transform_limits {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]
    [StarModule ℂ 𝒜] (P : StationaryDynamics 𝒜) (D : Detector P) (ħ : ℝ) (hħ : 0 < ħ)
    (ω : ℝ) (hω : ω ≠ 0) (δ : ℝ) :
    Tendsto (fun T => cosPairing P D.I D.I ω δ δ T) atTop (𝓝 (Sbar P D.I D.I ω)) ∧
      Tendsto (fun T => cosPairing P D.F D.F ω 0 0 T) atTop (𝓝 (Sbar P D.F D.F ω)) ∧
      Tendsto (fun T => cosPairing P D.I D.F ω δ 0 T + cosPairing P D.F D.I ω 0 δ T) atTop
        (𝓝 (((2 * (Complex.exp ((δ : ℂ) * Complex.I) * Sbar P D.I D.F ω).re : ℝ) : ℂ))) ∧
      Tendsto (fun T => cosPairing P D.I D.F ω δ 0 T - cosPairing P D.F D.I ω 0 δ T) atTop
        (𝓝 (∫ t : ℝ, ((Real.cos (ω * t + δ) : ℝ) : ℂ) *
          P.ρ₀ (P.τ t D.I * D.F - D.F * P.τ t D.I))) ∧
      (∫ t : ℝ, ((Real.cos (ω * t + δ) : ℝ) : ℂ) * P.ρ₀ (P.τ t D.I * D.F - D.F * P.τ t D.I)) =
        Complex.I * (ħ : ℂ) *
          ((Complex.exp ((δ : ℂ) * Complex.I) * chiTilde P ħ D.I D.F ω).re : ℂ) := by sorry

end QuantumNoise

