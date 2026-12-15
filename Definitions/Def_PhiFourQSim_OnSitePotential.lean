import Mathlib

set_option autoImplicit false

namespace PhiFourQSim

/-- **On-site potential, scalar form** `u(y) = (m₀²/2) y² + (λ₀/4!) y⁴` for a real field value `y`
(arXiv:1111.3633v2, Eq. (53), p. 26). Its least value over `y ∈ ℝ` is the `U_min` of Eq. (54).

**Formalization Note** `m0sq` is the real bare parameter `m₀²` (it may be `≤ 0`), not the square of
a real number; `4! = 24`. -/
noncomputable def onSitePoly (m0sq lam0 : ℝ) (y : ℝ) : ℝ :=
  m0sq / 2 * y ^ 2 + lam0 / 24 * y ^ 4

/-- **On-site potential operator** `U(x) = (m₀²/2) φ(x)² + (λ₀/4!) φ(x)⁴` built from the field
operator `φ(x)` (arXiv:1111.3633v2, Eq. (53), p. 26); powers are compositions of `ℂ`-linear maps
on the domain `K`. -/
noncomputable def onSitePotential {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (m0sq lam0 : ℝ) (φx : K →ₗ[ℂ] K) : K →ₗ[ℂ] K :=
  ((m0sq / 2 : ℝ) : ℂ) • φx ^ 2 + ((lam0 / 24 : ℝ) : ℂ) • φx ^ 4

end PhiFourQSim
