import Mathlib
import Definitions.Def_QuantumNoise_Detector
import Definitions.Def_QuantumNoise_S
import Definitions.Def_QuantumNoise_Sbar
import Definitions.Def_QuantumNoise_chi

namespace QuantumNoise

/-- **Eqs. (4.8a)–(4.8b)** (Clerk et al., arXiv:0810.4729v2, Sec. IV.A.2, p.22; printed p.22 = PDF
p.22). For a detector, `ħ > 0` and every frequency `ω`,
`S̄IF[ω] = ½ [SIF[ω] + SIF[−ω]*]` and `χIF[ω] − χFI[ω]* = −(i/ħ) [SIF[ω] − SIF[−ω]*]`.

**Formalization Note** `S̄IF` is the anticommutator transform (4.4c), `SIF` the unsymmetrized
spectrum (4.7), `χIF`, `χFI` the Kubo gains (4.3), (4.6); Fourier sign `e^{+iωt}` (Table I).
Correlators are integrable (`Detector`). -/
theorem sbar_and_gain_asymmetry {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]
    [StarModule ℂ 𝒜] (P : StationaryDynamics 𝒜) (D : Detector P) (ħ : ℝ) (hħ : 0 < ħ) (ω : ℝ) :
    Sbar P D.I D.F ω = (1 / 2 : ℂ) * (S P D.I D.F ω + starRingEnd ℂ (S P D.I D.F (-ω))) ∧
      chi P ħ D.I D.F ω - starRingEnd ℂ (chi P ħ D.F D.I ω) =
        -(Complex.I / (ħ : ℂ)) * (S P D.I D.F ω - starRingEnd ℂ (S P D.I D.F (-ω))) := by sorry

end QuantumNoise

