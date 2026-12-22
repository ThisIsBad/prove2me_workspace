import Mathlib
import Definitions.Def_ShadowBootstrap_braket
import Definitions.Def_ShadowBootstrap_residual
import Definitions.Def_ShallowShadows_ShadowNorm_IsCliffordPrimitive

open ClassicalShadow.Linear ShallowShadows.ShadowNorm

namespace ShadowBootstrap

/-- Cho, Kim, *Shadow bootstrapping: Nearly minimal-setting pure-state tomography with shallow
Clifford measurements*, arXiv:2611.06073 (version of November 2, 2026, sha256 34fab758…),
Lemma 4.2, p.12 (with Definition 4.1, Eq. (10), p.11): for fixed states `ρ, σ`, the residual
estimator `∆` of a basis `U ∼ E` and `S` shots on `ρ` satisfies `E[∆] = ρ − σ` and
`‖E[∆²] − (E[∆])²‖_op ≤ C(‖ρ − σ‖_F² + d/S)`, `C = O(1)`, `d = 2ⁿ`.

**Formalization Note** The ensemble is any finite Clifford ensemble (`IsCliffordPrimitive`) with
invertible shadow channel satisfying Eq. (8) of Lemma 3.8 with constant `C_F` for every state and
Hermitian observable ("Let E be a Clifford ensemble satisfying Lemma 3.8", Definition 4.1); the
constant is the explicit `C = C_F + 1`. The expectation is the finite sum over the basis label and
the `S` independent outcomes on `ρ` (`resExpect`); the frequencies are `f̂(z) = #{a : b_a = z}/S`. -/
theorem lemma_4_2 (CF : ℝ) (n : ℕ) {ι : Type} [Fintype ι] (E : Primitive n ι)
    (hCl : IsCliffordPrimitive E) (hinv : IsUnit (measChannel E))
    (hvar : ∀ ρ : Op n, WildeQIT.IsDensityOperator ρ → ∀ O : Op n, O.IsHermitian →
      snapVar E ρ O ≤ CF * frobSq O)
    (ρ σ : Op n) (hρ : WildeQIT.IsDensityOperator ρ) (hσ : WildeQIT.IsDensityOperator σ)
    (S : ℕ) (hS : 1 ≤ S) :
    resExpect E ρ S (fun i bs => residual E σ i (empFreq bs)) = ρ - σ ∧
      opNorm (resExpect E ρ S (fun i bs => residual E σ i (empFreq bs) * residual E σ i (empFreq bs))
          - resExpect E ρ S (fun i bs => residual E σ i (empFreq bs)) *
            resExpect E ρ S (fun i bs => residual E σ i (empFreq bs)))
        ≤ (CF + 1) * (frobSq (ρ - σ) + 2 ^ n / S) := by sorry

end ShadowBootstrap

