import Mathlib
import Definitions.Def_QuantumNoise_StationaryDynamics

namespace QuantumNoise

/-- The expectation `⟨Â B̂⟩₀` of the product of two finite-time cosine transforms
`Â = √(2/T) ∫_{−T/2}^{T/2} dt cos(ωt + δa) a(t)`, `B̂ = √(2/T) ∫_{−T/2}^{T/2} ds cos(ωs + δb) b(s)`,
expanded by linearity of the state:
`(2/T) ∫_{−T/2}^{T/2} dt ∫_{−T/2}^{T/2} ds cos(ωt + δa) cos(ωs + δb) ⟨a(t) b(s)⟩₀`.

Clerk et al., arXiv:0810.4729v2, Sec. IV.A.3, Eqs. (4.14a)–(4.14b), p.23 (printed p.23, PDF
p.23), with `a = Î`, `δa = δ` and `b = F̂`, `δb = 0`. Then `(ΔA)² = ⟨ÂÂ⟩`, `(ΔB)² = ⟨B̂B̂⟩`,
`⟨{Â, B̂}⟩ = ⟨ÂB̂⟩ + ⟨B̂Â⟩` and `⟨[Â, B̂]⟩ = ⟨ÂB̂⟩ − ⟨B̂Â⟩` are values of this function.

**Formalization Note** The operator-valued integrals `Â`, `B̂` are not elements of an abstract
∗-algebra; only their second moments enter (4.15), and those are these double integrals of
correlators (iterated interval integrals). -/
noncomputable def cosPairing {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜]
    (P : StationaryDynamics 𝒜) (a b : 𝒜) (ω δa δb T : ℝ) : ℂ :=
  ((2 / T : ℝ) : ℂ) * ∫ t in (-T / 2)..(T / 2), ∫ s in (-T / 2)..(T / 2),
    ((Real.cos (ω * t + δa) * Real.cos (ω * s + δb) : ℝ) : ℂ) * P.ρ₀ (P.τ t a * P.τ s b)

end QuantumNoise
