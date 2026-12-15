import Mathlib

namespace QuantumNoise

/-- A **state** on a unital ∗-algebra `𝒜` over `ℂ`: a `ℂ`-linear functional `ρ` with `ρ 1 = 1`
that is positive, `ρ (x⋆ x) ≥ 0` (real and non-negative) for every `x`.

This is the expectation `⟨·⟩₀ = Tr(ρ̂₀ ·)` of Clerk et al., *Introduction to Quantum Noise,
Measurement and Amplification*, arXiv:0810.4729v2, Sec. IV.A.2, p.21 (printed p.21, PDF p.21),
"some unspecified density matrix ρ̂₀", and the expectation in the uncertainty relation (4.13), p.23.

**Formalization Note** The algebra is any unital ∗-algebra over `ℂ`, with no norm and no C∗
axiom, so that unbounded observables such as the cavity photon number `F̂ = n̂` (Sec. III.B) are
covered; a density matrix with bounded observables is the special case `ρ x = Tr(ρ̂₀ x)`.
Positivity is written as `Im ρ(x⋆x) = 0` and `Re ρ(x⋆x) ≥ 0`. Hermiticity `ρ(x⋆) = conj ρ(x)`
follows from positivity and `ρ 1 = 1` and is not assumed separately. -/
def IsState {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] (ρ : 𝒜 →ₗ[ℂ] ℂ) : Prop :=
  ρ 1 = 1 ∧ ∀ x : 𝒜, (ρ (star x * x)).im = 0 ∧ 0 ≤ (ρ (star x * x)).re

end QuantumNoise
