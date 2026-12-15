import Mathlib
import Definitions.Def_PhiFourQSim_FiniteDifference
import Definitions.Def_PhiFourQSim_OnSitePotential

set_option autoImplicit false

namespace PhiFourQSim

/-- **Lattice φ⁴ Hamiltonian**, Eq. (15) (= Eq. (3) at parameters `m₀², λ₀`):
`H = Σ_{x∈Ω} a^d [½ π(x)² + ½ (∇_aφ)²(x) + ½ m₀² φ(x)² + (λ₀/4!) φ(x)⁴]`
(arXiv:1111.3633v2, Eq. (3), p. 5; Eq. (15), p. 17).

**Formalization Note** `Ω` is any finite type of sites, `a` the lattice spacing, `d` the number of
spatial dimensions, `m0sq` the real bare parameter `m₀²` (any sign), `lam0` the bare coupling;
`φ, π : Ω → (K →ₗ[ℂ] K)` are the field operators on a common invariant domain `K`, and `c` the
real finite-difference stencil of `gradComp`. The last two terms are `onSitePotential m0sq lam0 (φ x)`
(Eq. (53)). `H(s)` of Eq. (15) is this operator at the parameters `m₀²(s), λ₀(s)`. -/
noncomputable def hamiltonian {Ω K : Type*} [Fintype Ω] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (a : ℝ) (d : ℕ) (m0sq lam0 : ℝ) (φ π : Ω → K →ₗ[ℂ] K)
    (c : Ω → Fin d → Ω → ℝ) : K →ₗ[ℂ] K :=
  ∑ x, ((a ^ d : ℝ) : ℂ) •
    ((1 / 2 : ℂ) • π x ^ 2 + (1 / 2 : ℂ) • gradSq φ c x + onSitePotential m0sq lam0 (φ x))

end PhiFourQSim
