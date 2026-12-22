import Mathlib
import Definitions.Def_ShadowBootstrap_condEst
import Definitions.Def_ShallowShadows_ShadowNorm_IsCliffordPrimitive

open ClassicalShadow.Linear ShallowShadows.ShadowNorm

namespace ShadowBootstrap

/-- Cho, Kim, *Shadow bootstrapping: Nearly minimal-setting pure-state tomography with shallow
Clifford measurements*, arXiv:2611.06073 (version of November 2, 2026, sha256 34fab758…),
Lemma 5.9, p.19, with Corollary 5.10, pp.20 and 33: fix `x ∈ {0,1}^ℓ`. For any Hermitian
observable `O` on the suffix, the estimator of Eq. (20) satisfies `E[ô] = p_x Tr(Oψ_x)` and
`Var[ô] ≤ (C‖O‖_F²/N_ℓ)(p_x² + p_x/S_ℓ)`; for any (complex) suffix observable `O`,
`E[|ô − p_x Tr(Oψ_x)|²] ≤ (C‖O‖_F²/N_ℓ)(p_x² + p_x/S_ℓ)`.

**Formalization Note** The suffix has `j = n − ℓ` qubits and its ensemble `E` is any finite
Clifford ensemble with invertible shadow channel satisfying Eq. (8) with constant `C_F` for every
state (Lemma 5.4's assumption); the constant is the explicit `C = C_F + 1`. `p_x Tr(Oψ_x)` is
written `Tr(O φ_xφ_x†)` with `φ_x = (⟨x| ⊗ I)|ψ⟩`, `p_x = ‖φ_x‖₂²`, which avoids dividing by `p_x`
when `p_x = 0`. The data are `N_ℓ` independent bases, each measured with `I_{2^ℓ} ⊗ U_i` on `S_ℓ`
fresh copies of `|ψ⟩` (Eq. (18)); the estimator reads their histograms. The statement is made for
every complex `O` (Corollary 5.10); for Hermitian `O` the estimator is real and the second
conjunct is Lemma 5.9's variance bound. -/
theorem lemma_5_9 (CF : ℝ) (n j : ℕ) (hj : j ≤ n) {ι : Type} [Fintype ι] (E : Primitive j ι)
    (hCl : IsCliffordPrimitive E) (hinv : IsUnit (measChannel E))
    (hvar : ∀ ρ : Op j, WildeQIT.IsDensityOperator ρ → ∀ O : Op j, O.IsHermitian →
      snapVar E ρ O ≤ CF * frobSq O)
    (ψ : Bits n → ℂ) (hψ : IsUnitVec ψ) (x : Bits (n - j)) (N S : ℕ) (hN : 1 ≤ N) (hS : 1 ≤ S)
    (O : Op j) :
    ∑ data : Fin N → ι × (Fin S → Bits (n - j) × Bits j),
        ((levelWeight E ψ data : ℝ) : ℂ) *
          condEst E x O S (fun i => ((data i).1, histOf (data i).2))
      = (O * ketbra (cond ψ x) (cond ψ x)).trace ∧
    ∑ data : Fin N → ι × (Fin S → Bits (n - j) × Bits j),
        levelWeight E ψ data *
          ‖condEst E x O S (fun i => ((data i).1, histOf (data i).2))
            - (O * ketbra (cond ψ x) (cond ψ x)).trace‖ ^ 2
      ≤ (CF + 1) * frobSq O / N *
          (vnormSq (cond ψ x) ^ 2 + vnormSq (cond ψ x) / S) := by sorry

end ShadowBootstrap

