import Mathlib
import Definitions.Def_QuantumNoise_chi

namespace QuantumNoise

/-- The **gain asymmetry** `χ̃_{ab}[ω] = χ_{ab}[ω] − (χ_{ba}[ω])*`; for `a = Î`, `b = F̂` it is
`χ̃IF[ω] ≡ χIF[ω] − (χFI[ω])*`, the asymmetry between gain and reverse gain.

Clerk et al., arXiv:0810.4729v2, Sec. IV.A.3, Eq. (4.10), p.22 (printed p.22, PDF p.22). -/
noncomputable def chiTilde {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜]
    (P : StationaryDynamics 𝒜) (ħ : ℝ) (a b : 𝒜) (ω : ℝ) : ℂ :=
  chi P ħ a b ω - starRingEnd ℂ (chi P ħ b a ω)

end QuantumNoise
