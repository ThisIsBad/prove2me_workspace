import Mathlib
import Definitions.Def_WildeQIT_traceNorm
import Definitions.Def_DeFinettiSDP_Hierarchy_Conditional
open Matrix
open scoped ComplexOrder

namespace DeFinettiSDP.Hierarchy

/-- **Lemma 2.1, second inequality** (arXiv:1810.12197v3, p. 6). Let `ρ` be a classical-quantum
state on `A ⊗ Z₁ ⋯ Z_{n+1}` (the page's `n` is `n + 1` here), with the `Z`-systems classical
(alphabet `Fin t`), given by its blocks `ρ z ⪰ 0` with `∑_z Tr ρ z = 1`, and invariant under
every permutation of `Z₁, …, Z_{n+1}`. Then there is `0 ≤ m < n + 1` such that
`E_{z^m_1} ‖ρ_{A Z_{m+1}|z^m_1} − ρ_{A|z^m_1} ⊗ ρ_{Z_{m+1}|z^m_1}‖₁² ≤ (2 ln 2) log₂ d_A / (n + 1)`,
the expectation being over the first `m` outcomes with their probabilities. -/
theorem lemma_2_1 {dA t n : ℕ} (ρ : (Fin (n + 1) → Fin t) → Matrix (Fin dA) (Fin dA) ℂ)
    (hpos : ∀ z, (ρ z).PosSemidef) (htr : ∑ z, Matrix.trace (ρ z) = 1)
    (hsym : ∀ (π : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → Fin t), ρ (z ∘ π) = ρ z) :
    ∃ m : ℕ, m ≤ n ∧
      ∑ w : Fin m → Fin t, pZ ρ m w * (WildeQIT.traceNorm (condAZ ρ m w - prodAZ ρ m w)) ^ 2 ≤
        2 * Real.log 2 * Real.logb 2 (dA : ℝ) / ((n : ℝ) + 1) := by sorry

end DeFinettiSDP.Hierarchy

