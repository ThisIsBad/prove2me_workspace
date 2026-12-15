import Mathlib

set_option autoImplicit false

namespace PhiFourQSim

/-- **Expectation value** `⟨ψ|A|ψ⟩ := Re ⟪ψ, A ψ⟫` of an operator `A` in a state `ψ`
(arXiv:1111.3633v2, pp. 22-26; a state of the field is a normalized wavefunction, Eq. (26), p. 22).

**Formalization Note** `K` is a complex inner-product space playing the role of a common
invariant domain of the field operators inside the Hilbert space of wavefunctions (for instance
Schwartz functions on `ℝ^Ω` inside `L²(ℝ^Ω)`), and `A` is a `ℂ`-linear map `K → K`. For a
symmetric (Hermitian) `A`, `⟪ψ, A ψ⟫` is real, so taking the real part loses nothing; every use in
this mission applies `expect` to a symmetric operator. Normalization `‖ψ‖ = 1` is a hypothesis of
the theorems, not part of this definition. -/
noncomputable def expect {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (A : K →ₗ[ℂ] K) (ψ : K) : ℝ :=
  RCLike.re (inner ℂ ψ (A ψ))

end PhiFourQSim
