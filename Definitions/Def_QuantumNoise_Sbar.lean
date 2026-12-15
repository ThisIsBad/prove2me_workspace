import Mathlib
import Definitions.Def_QuantumNoise_StationaryDynamics

namespace QuantumNoise

/-- The **symmetrized quantum noise spectral density**
`S̄_{ab}[ω] = ½ ∫_{−∞}^{∞} dt e^{iωt} ⟨{a(t), b(0)}⟩₀`, with `{x, y} = xy + yx`.

Clerk et al., arXiv:0810.4729v2, Sec. IV.A.2, Eqs. (4.4a)–(4.4c), p.22 (printed p.22, PDF p.22):
`S̄FF`, `S̄II`, `S̄IF`.

**Formalization Note** Fourier convention `e^{+iωt}` (Table I). For self-adjoint `a = b`
(`S̄II`, `S̄FF`) the value is real (the integrand is real and even in `t`); statements use its
real part `.re`, which loses nothing. The relation (4.8a) to `S_{ab}` is a theorem (milestone),
not this definition. -/
noncomputable def Sbar {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜]
    (P : StationaryDynamics 𝒜) (a b : 𝒜) (ω : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∫ t : ℝ, Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) *
    P.ρ₀ (P.τ t a * b + b * P.τ t a)

end QuantumNoise
