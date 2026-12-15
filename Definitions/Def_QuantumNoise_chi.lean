import Mathlib
import Definitions.Def_QuantumNoise_StationaryDynamics

namespace QuantumNoise

/-- The **Kubo linear-response gain** (susceptibility)
`χ_{ab}[ω] = ∫ dt e^{iωt} χ_{ab}(t)`, with `χ_{ab}(t) = −(i/ħ) θ(t) ⟨[a(t), b(0)]⟩₀`.

Clerk et al., arXiv:0810.4729v2, Sec. IV.A.2, Eq. (4.3) (`χIF`, the gain), Eq. (4.6) (`χFI`, the
reverse gain), p.21–22, and Eq. (5.49) (`χII`), p.35 (printed = PDF pages).

**Formalization Note** The Heaviside factor `θ(t)` is the restriction of the integral to
`t ∈ (0, ∞)` (`Set.Ioi 0`); the value of `θ(0)` is irrelevant, `{0}` being a null set. Fourier
convention `e^{+iωt}` (Table I). `ħ` is a real parameter (`ħ > 0` in every statement). -/
noncomputable def chi {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜]
    (P : StationaryDynamics 𝒜) (ħ : ℝ) (a b : 𝒜) (ω : ℝ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) *
    ((-Complex.I / (ħ : ℂ)) * P.ρ₀ (P.τ t a * b - b * P.τ t a))

end QuantumNoise
