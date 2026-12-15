import Mathlib
import Definitions.Def_QuantumNoise_IsState

namespace QuantumNoise

/-- **Eq. (4.13)**, the Heisenberg uncertainty relation with the anticommutator term (Clerk et al.,
arXiv:0810.4729v2, Sec. IV.A.3, p.23; printed p.23 = PDF p.23, citing Gottfried 1966): for
Hermitian `Â`, `B̂` with `⟨Â⟩ = ⟨B̂⟩ = 0`,
`(ΔA)² (ΔB)² ≥ ¼ ⟨{Â, B̂}⟩² + ¼ |⟨[Â, B̂]⟩|²`, where `(ΔA)² = ⟨Â²⟩`, `(ΔB)² = ⟨B̂²⟩`.

**Formalization Note** The expectation is any state `ρ` on any unital ∗-algebra over `ℂ`
(`IsState`). `⟨Â²⟩`, `⟨B̂²⟩` are real by positivity and enter through `.re`; `⟨{Â, B̂}⟩` is real and
`⟨{Â, B̂}⟩²` is written `‖⟨{Â, B̂}⟩‖²`. -/
theorem uncertainty_relation {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜]
    (ρ : 𝒜 →ₗ[ℂ] ℂ) (hρ : IsState ρ) (A B : 𝒜) (hA : star A = A) (hB : star B = B)
    (hA0 : ρ A = 0) (hB0 : ρ B = 0) :
    (1 / 4 : ℝ) * ‖ρ (A * B + B * A)‖ ^ 2 + (1 / 4 : ℝ) * ‖ρ (A * B - B * A)‖ ^ 2 ≤
      (ρ (A * A)).re * (ρ (B * B)).re := by sorry

end QuantumNoise

