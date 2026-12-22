import Mathlib
import Definitions.Def_ShadowBootstrap_braket
import Definitions.Def_ShadowBootstrap_twoLayer

open ClassicalShadow.Linear ShallowShadows.ShadowNorm

namespace ShadowBootstrap

/-- Cho, Kim, *Shadow bootstrapping: Nearly minimal-setting pure-state tomography with shallow
Clifford measurements*, arXiv:2611.06073 (version of November 2, 2026, sha256 34fab758…),
Lemma 3.8, Eq. (8), p.10 (cited from [COK26, Theorem 1]): for the two-layer Clifford ensemble
with block size `k ≥ 8` satisfying `k2^{k/2} = Ω(n)`, every Hermitian observable `O` satisfies
`Var[Tr(Oρ̂)] ≤ C_F ‖O‖_F²` with `C_F = O(1)`.

**Formalization Note** `k2^{k/2} = Ω(n)` is read as `k2^{k/2} ≥ c·n` for a constant `c > 0`; the
constant `C_F` depends on `c` only, and is chosen before `k`, `m`, the state and the observable.
The register has `n = km` qubits (`k` an even divisor of `n`, Definition 3.1). The variance is
under every state `ρ` (the record `(U, b)` is drawn by sampling `U ∼ E2L` and measuring `ρ`);
`snapVar` takes the real part of `Tr(Oρ̂)`, which is real for Hermitian `O`. The statement also
asserts that the shadow channel is invertible, which the definition of `ρ̂ = M⁻¹(U†|b⟩⟨b|U)`
presupposes. -/
theorem lemma_3_8 :
    ∀ c : ℝ, 0 < c → ∃ CF : ℝ, ∀ (k m : ℕ) [Fintype (CliffordLabel k)],
      8 ≤ k → Even k → 0 < m → c * ((k * m : ℕ) : ℝ) ≤ (k : ℝ) * 2 ^ (k / 2) →
        IsUnit (measChannel (twoLayer k m)) ∧
        ∀ ρ : Op (k * m), WildeQIT.IsDensityOperator ρ → ∀ O : Op (k * m), O.IsHermitian →
          snapVar (twoLayer k m) ρ O ≤ CF * frobSq O := by sorry

end ShadowBootstrap

