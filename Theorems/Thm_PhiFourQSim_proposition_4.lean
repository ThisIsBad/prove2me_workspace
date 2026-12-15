import Mathlib
import Definitions.Def_PhiFourQSim_physVol
import Definitions.Def_PhiFourQSim_expect
import Definitions.Def_PhiFourQSim_hamiltonian

set_option autoImplicit false

namespace PhiFourQSim

/-- **Proposition 4** (arXiv:1111.3633v2, Proposition 4, p. 26). Let `H` be the lattice φ⁴
Hamiltonian of Eq. (15) with `m₀² ≤ 0` and `λ₀ > 0`, and let `ψ` be a state with
`⟨ψ|H|ψ⟩ ≤ E`. Then for every site `x`,
`⟨ψ|φ(x)²|ψ⟩ ≤ −24m₀²/λ₀ + √(36m₀⁴/λ₀² + (24/(λ₀a^d))(E + 3(𝒱 − a^d)m₀⁴/(2λ₀)))` (51) and
`⟨ψ|π(x)²|ψ⟩ ≤ (2/a^d)(E + 3𝒱m₀⁴/(2λ₀))` (52), where `𝒱 = card Ω · a^d` is the physical volume.

**Formalization Note** As in Proposition 3: any finite site type `Ω`, any real finite-difference
stencil `c`, symmetric field operators on a common invariant domain `K`, the canonical commutation
relations not assumed, a state is a unit vector, `⟨ψ|A|ψ⟩ = Re ⟪ψ, Aψ⟫`, `m₀⁴ = m0sq ^ 2`. The
radicand of (51) is nonnegative whenever the hypotheses hold (by Eq. (55)), so `Real.sqrt` is never
clamped. The printed constant `−24m₀²/λ₀` is kept (the proof's quadratic formula gives the sharper
`−6m₀²/λ₀`, and `−24m₀²/λ₀ ≥ −6m₀²/λ₀` since `m₀² ≤ 0`). -/
theorem proposition_4 {Ω K : Type*} [Fintype Ω] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (a : ℝ) (d : ℕ) (m0sq lam0 E : ℝ) (ha : 0 < a) (hm : m0sq ≤ 0) (hlam : 0 < lam0)
    (φ π : Ω → K →ₗ[ℂ] K) (hφ : ∀ x, (φ x).IsSymmetric) (hπ : ∀ x, (π x).IsSymmetric)
    (c : Ω → Fin d → Ω → ℝ) (ψ : K) (hψ : ‖ψ‖ = 1)
    (hE : expect (hamiltonian a d m0sq lam0 φ π c) ψ ≤ E) (x : Ω) :
    expect (φ x ^ 2) ψ ≤
      -(24 * m0sq / lam0) +
        Real.sqrt (36 * m0sq ^ 2 / lam0 ^ 2 +
          24 / (lam0 * a ^ d) * (E + 3 * (physVol Ω a d - a ^ d) * m0sq ^ 2 / (2 * lam0))) ∧
    expect (π x ^ 2) ψ ≤ 2 / a ^ d * (E + 3 * physVol Ω a d * m0sq ^ 2 / (2 * lam0)) := by sorry

end PhiFourQSim

