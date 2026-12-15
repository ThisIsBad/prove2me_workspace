import Mathlib
import Definitions.Def_PhiFourQSim_expect
import Definitions.Def_PhiFourQSim_hamiltonian

set_option autoImplicit false

namespace PhiFourQSim

/-- **Proposition 3** (arXiv:1111.3633v2, Proposition 3, p. 25). Let `H` be the lattice φ⁴
Hamiltonian of Eq. (15) with `m₀² > 0` and `λ₀ ≥ 0`, and let `ψ` be a state with
`⟨ψ|H|ψ⟩ ≤ E`. Then for every site `x`,
`⟨ψ|φ(x)²|ψ⟩ ≤ 2E/(a^d m₀²)` (45) and `⟨ψ|π(x)²|ψ⟩ ≤ 2E/a^d` (46).

**Formalization Note** The lattice is any finite type `Ω`, the finite difference any real
stencil `c`, the field operators any symmetric `ℂ`-linear maps `φ(x), π(x)` on a common invariant
domain `K` (the canonical commutation relations (2) are not assumed: the proof does not use them);
a state is a unit vector `ψ ∈ K`; `⟨ψ|A|ψ⟩ = Re ⟪ψ, Aψ⟫`. -/
theorem proposition_3 {Ω K : Type*} [Fintype Ω] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (a : ℝ) (d : ℕ) (m0sq lam0 E : ℝ) (ha : 0 < a) (hm : 0 < m0sq) (hlam : 0 ≤ lam0)
    (φ π : Ω → K →ₗ[ℂ] K) (hφ : ∀ x, (φ x).IsSymmetric) (hπ : ∀ x, (π x).IsSymmetric)
    (c : Ω → Fin d → Ω → ℝ) (ψ : K) (hψ : ‖ψ‖ = 1)
    (hE : expect (hamiltonian a d m0sq lam0 φ π c) ψ ≤ E) (x : Ω) :
    expect (φ x ^ 2) ψ ≤ 2 * E / (a ^ d * m0sq) ∧
    expect (π x ^ 2) ψ ≤ 2 * E / a ^ d := by sorry

end PhiFourQSim

