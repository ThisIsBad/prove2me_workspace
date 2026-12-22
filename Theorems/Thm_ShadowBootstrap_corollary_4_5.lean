import Mathlib
import Definitions.Def_ShadowBootstrap_stagesExpect
import Definitions.Def_ShallowShadows_ShadowNorm_IsCliffordPrimitive

open ClassicalShadow.Linear ShallowShadows.ShadowNorm

namespace ShadowBootstrap

/-- Cho, Kim, *Shadow bootstrapping: Nearly minimal-setting pure-state tomography with shallow
Clifford measurements*, arXiv:2611.06073 (version of November 2, 2026, sha256 34fab758…),
Corollary 4.5, p.15: fix an initial estimate `σ₀` with `Tr(ψσ₀) ≥ 1/2`. For any `ϵ ∈ (0, 1)`, let
`J := ⌈log₂(1/(2ϵ))⌉`. There exist choices of `N_t, S_t` for `t = 1, …, J` such that
`E[1 − Tr(ψσ_J)] ≤ ϵ` and `Σ_t N_t = O(log(1/ϵ))`, `Σ_t N_t S_t = O(d/ϵ)`.

**Formalization Note** The choices are the proof's, `N_t := ⌈16(C + 1)⌉` and `S_t := d 2^{t−1}`,
with `C = C_F + 1` the constant of Lemma 4.2 for an ensemble satisfying Eq. (8) with `C_F`; stated
for these choices, the theorem implies the printed "there exist choices". The `O(·)` constant `K`
depends on `C_F` only. `J` is `0` when `⌈log₂(1/(2ϵ))⌉ ≤ 0` (`ϵ ≥ 1/2`). The stages use independent
bases and disjoint copies; `stagesExpect` is the expectation over all stages' data, and `σ_J`
results from Eqs. (12)–(13) with the fixed vector `σ₀`. -/
theorem corollary_4_5 :
    ∀ CF : ℝ, ∃ K : ℝ, ∀ (n : ℕ) {ι : Type} [Fintype ι] (E : Primitive n ι),
      IsCliffordPrimitive E → IsUnit (measChannel E) →
      (∀ ρ : Op n, WildeQIT.IsDensityOperator ρ → ∀ O : Op n, O.IsHermitian →
        snapVar E ρ O ≤ CF * frobSq O) →
      ∀ ψ σ₀ : Bits n → ℂ, IsUnitVec ψ → IsUnitVec σ₀ → 1 / 2 ≤ ‖braket ψ σ₀‖ ^ 2 →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        stagesExpect E ψ σ₀
            ((List.range (⌈Real.logb 2 (1 / (2 * ε))⌉).toNat).map
              fun t => (⌈16 * (CF + 2)⌉₊, 2 ^ n * 2 ^ t))
            σ₀ (fun σ => 1 - ‖braket ψ σ‖ ^ 2) ≤ ε ∧
        ((((List.range (⌈Real.logb 2 (1 / (2 * ε))⌉).toNat).map
              fun _ => ⌈16 * (CF + 2)⌉₊).sum : ℕ) : ℝ) ≤ K * Real.log (1 / ε) ∧
        ((((List.range (⌈Real.logb 2 (1 / (2 * ε))⌉).toNat).map
              fun t => ⌈16 * (CF + 2)⌉₊ * (2 ^ n * 2 ^ t)).sum : ℕ) : ℝ) ≤ K * 2 ^ n / ε := by sorry

end ShadowBootstrap

