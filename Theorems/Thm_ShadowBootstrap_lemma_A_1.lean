import Mathlib
import Definitions.Def_ShadowBootstrap_braket
import Definitions.Def_ShadowBootstrap_tensorEnsemble

open ClassicalShadow.Linear

namespace ShadowBootstrap

/-- Cho, Kim, *Shadow bootstrapping: Nearly minimal-setting pure-state tomography with shallow
Clifford measurements*, arXiv:2611.06073 (version of November 2, 2026, sha256 34fab758…),
Lemma A.1, p.33 (extension of [COK26, Lemma 25]): let `E_A`, `E_B` be independent unitary
ensembles on `n_A` and `n_B` qubits with invertible shadow channels such that, for every state and
Hermitian observable, `Var[Tr(O_A ρ̂_A)] ≤ C_A‖O_A‖_F²` and `Var[Tr(O_B ρ̂_B)] ≤ C_B‖O_B‖_F²`. Then for
every joint state `ρ_AB` and Hermitian observable `O_AB` the matched shadow estimator of
`E_A ⊗ E_B` satisfies `Var[Tr(O_AB ρ̂_AB)] ≤ (C_A + 1)(C_B + 1)‖O_AB‖_F²`.

**Formalization Note** The ensembles are arbitrary finite unitary ensembles (not necessarily
Clifford). `E_A` acts on the first `n_A` qubits of the joint register. The statement also asserts
that the shadow channel of `E_A ⊗ E_B` is invertible, which its matched shadow estimator
presupposes. -/
theorem lemma_A_1 {a b : ℕ} {ιA ιB : Type} [Fintype ιA] [Fintype ιB] (EA : Primitive a ιA)
    (EB : Primitive b ιB) (hA : IsUnit (measChannel EA)) (hB : IsUnit (measChannel EB))
    (CA CB : ℝ)
    (hvarA : ∀ ρ : Op a, WildeQIT.IsDensityOperator ρ → ∀ O : Op a, O.IsHermitian →
      snapVar EA ρ O ≤ CA * frobSq O)
    (hvarB : ∀ ρ : Op b, WildeQIT.IsDensityOperator ρ → ∀ O : Op b, O.IsHermitian →
      snapVar EB ρ O ≤ CB * frobSq O) :
    IsUnit (measChannel (tensorEnsemble EA EB)) ∧
      ∀ ρ : Op (a + b), WildeQIT.IsDensityOperator ρ → ∀ O : Op (a + b), O.IsHermitian →
        snapVar (tensorEnsemble EA EB) ρ O ≤ (CA + 1) * (CB + 1) * frobSq O := by sorry

end ShadowBootstrap

