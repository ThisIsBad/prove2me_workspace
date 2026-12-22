import Mathlib
import Definitions.Def_ShadowBootstrap_stagesExpect
import Definitions.Def_ShallowShadows_ShadowNorm_IsCliffordPrimitive

open ClassicalShadow.Linear ShallowShadows.ShadowNorm

namespace ShadowBootstrap

/-- Cho, Kim, *Shadow bootstrapping: Nearly minimal-setting pure-state tomography with shallow
Clifford measurements*, arXiv:2611.06073 (version of November 2, 2026, sha256 34fab758…),
Lemma 4.3, p.14 (with Eqs. (12)–(14)): for a fixed current estimate `σ_{t−1}`, the expectation
over the `N_t` bases and their outcomes at stage `t` satisfies
`E[‖|e_t⟩‖₂² | σ_{t−1}] ≤ (2C/N_t)(1 − Tr(ψσ_{t−1}) + d/(2S_t))`.

**Formalization Note** The ensemble is any finite Clifford ensemble with invertible shadow channel
satisfying Eq. (8) with constant `C_F` (Lemma 4.2's hypotheses), and `C = C_F + 1` is Lemma 4.2's
constant. `|e_t⟩ = ((1/N_t) Σ_i ∆_{t,i} − (ψ − σ_{t−1}))|σ₀⟩` (Eq. (14)); the `N_t` bases are
independent draws from `E`, each measured on `S_t` fresh copies of `|ψ⟩`. `ψ`, `σ₀`, `σ_{t−1}` are
unit vectors and `Tr(ψσ_{t−1}) = |⟨ψ|σ_{t−1}⟩|²`. -/
theorem lemma_4_3 (CF : ℝ) (n : ℕ) {ι : Type} [Fintype ι] (E : Primitive n ι)
    (hCl : IsCliffordPrimitive E) (hinv : IsUnit (measChannel E))
    (hvar : ∀ ρ : Op n, WildeQIT.IsDensityOperator ρ → ∀ O : Op n, O.IsHermitian →
      snapVar E ρ O ≤ CF * frobSq O)
    (ψ σ₀ σprev : Bits n → ℂ) (hψ : IsUnitVec ψ) (hσ₀ : IsUnitVec σ₀) (hσ : IsUnitVec σprev)
    (N S : ℕ) (hN : 1 ≤ N) (hS : 1 ≤ S) :
    ∑ data : Fin N → ι × (Fin S → Bits n), stageWeight E ψ data *
        vnormSq (stageError ψ σ₀ σprev
          (stageCorrection E σprev S fun i => ((data i).1, histOf (data i).2)))
      ≤ 2 * (CF + 1) / N * (1 - ‖braket ψ σprev‖ ^ 2 + 2 ^ n / (2 * S)) := by sorry

end ShadowBootstrap

