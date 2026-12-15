import Mathlib
import Definitions.Def_PhiFourQSim_physVol
import Definitions.Def_PhiFourQSim_expect
import Definitions.Def_PhiFourQSim_OnSitePotential

set_option autoImplicit false

namespace PhiFourQSim

/-- **Eq. (54)-(55) (proof of Proposition 4)** (arXiv:1111.3633v2, p. 26). Let `m₀² ≤ 0 < λ₀`.
(54) The least value of the on-site potential `u(y) = (m₀²/2) y² + (λ₀/4!) y⁴` over real field
values `y` is `U_min = −3m₀⁴/(2λ₀)` (attained).
(55) For every finite lattice `Ω`, spacing `a > 0`, dimension `d`, symmetric field operators
`φ(x)` on a domain `K` and every normalized `ψ ∈ K`,
`⟨ψ| Σ_x a^d U(x) |ψ⟩ ≥ −3 𝒱 m₀⁴/(2λ₀)`, with `𝒱 = card Ω · a^d` the physical volume.

**Formalization Note** `U_min`, called the "minimal eigenvalue" of `U(x)` on p. 26, is formalized
as the least value of the real polynomial `u` (the spectrum of `φ(x)` is continuous, so `U(x)` has no
eigenvectors); `m₀⁴ = m0sq ^ 2`. -/
theorem eq_54 {Ω K : Type*} [Fintype Ω] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (m0sq lam0 : ℝ) (hm : m0sq ≤ 0) (hlam : 0 < lam0) :
    IsLeast (Set.range (onSitePoly m0sq lam0)) (-(3 * m0sq ^ 2 / (2 * lam0))) ∧
    ∀ (a : ℝ) (d : ℕ), 0 < a → ∀ (φ : Ω → K →ₗ[ℂ] K), (∀ x, (φ x).IsSymmetric) →
      ∀ ψ : K, ‖ψ‖ = 1 →
        -3 * physVol Ω a d * m0sq ^ 2 / (2 * lam0) ≤
          expect (∑ x, ((a ^ d : ℝ) : ℂ) • onSitePotential m0sq lam0 (φ x)) ψ := by sorry

end PhiFourQSim

