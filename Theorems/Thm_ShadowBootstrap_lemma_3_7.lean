import Mathlib
import Definitions.Def_ShadowBootstrap_braket
import Definitions.Def_ShadowBootstrap_twoLayer
import Definitions.Def_ShadowBootstrap_shadowSecondMoment

open ClassicalShadow.Linear ShallowShadows.ShadowNorm

namespace ShadowBootstrap

/-- Cho, Kim, *Shadow bootstrapping: Nearly minimal-setting pure-state tomography with shallow
Clifford measurements*, arXiv:2611.06073 (version of November 2, 2026, sha256 34fab758…),
Lemma 3.7, Eq. (7), p.10 (cited from [CK25a, Appendix D]): for the two-layer Clifford ensemble with
block size `k ≥ 2` satisfying `k2^{k/2} = Ω(n)`,
`‖E ρ̂²‖_op = ‖E M⁻¹(U†|b⟩⟨b|U)²‖_op = O(d)`, `d = 2ⁿ`.

**Formalization Note** `k2^{k/2} = Ω(n)` is read as `k2^{k/2} ≥ c·n` for a constant `c > 0`; the
`O(d)` constant depends on `c` only. The register has `n = km` qubits (`k` an even divisor of `n`).
The outcome `b` is drawn from the state `ρ` measured in the basis `U`, for every state `ρ` (the
lemma names no state; Lemma 4.2 uses it for the unknown state). The statement also asserts that
the shadow channel is invertible, which `ρ̂ = M⁻¹(U†|b⟩⟨b|U)` presupposes. -/
theorem lemma_3_7 :
    ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ (k m : ℕ) [Fintype (CliffordLabel k)],
      2 ≤ k → Even k → 0 < m → c * ((k * m : ℕ) : ℝ) ≤ (k : ℝ) * 2 ^ (k / 2) →
        IsUnit (measChannel (twoLayer k m)) ∧
        ∀ ρ : Op (k * m), WildeQIT.IsDensityOperator ρ →
          opNorm (shadowSecondMoment (twoLayer k m) ρ) ≤ C * 2 ^ (k * m) := by sorry

end ShadowBootstrap

