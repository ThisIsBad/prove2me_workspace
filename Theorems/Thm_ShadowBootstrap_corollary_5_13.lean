import Mathlib
import Definitions.Def_ShadowBootstrap_recon
import Definitions.Def_ShallowShadows_ShadowNorm_IsCliffordPrimitive

open ClassicalShadow.Linear ShallowShadows.ShadowNorm

namespace ShadowBootstrap

/-- Cho, Kim, *Shadow bootstrapping: Nearly minimal-setting pure-state tomography with shallow
Clifford measurements*, arXiv:2611.06073 (version of November 2, 2026, sha256 34fab758…),
Corollary 5.13, p.21 (expected reconstruction error): for the recursive reconstruction,
`E[1 − |⟨ψ|ψ̂_∅⟩|²] ≤ 4√C Σ_{ℓ=0}^{n−1} (1/√N_ℓ + √(2^ℓ/(N_ℓ S_ℓ)))`.

**Formalization Note** The level with `j = n − ℓ` suffix qubits uses the ensemble `E j`, any finite
Clifford ensemble with invertible shadow channel satisfying Eq. (8) with one constant `C_F` for
every state (Lemma 5.4's measurement assumptions); `C = C_F + 1` is the constant of Lemma 5.9. The
reconstruction is `recon` (§5.3–5.5, Algorithm 3) with leaves `1 ∈ ℂ` and any eigenvector rule
`choose` satisfying `IsTopEigRule`; the levels use independent bases and disjoint copies, and the
expectation is over all levels' data (`initExpect`). `N_ℓ, S_ℓ ≥ 1`. -/
theorem corollary_5_13 (CF : ℝ) (n : ℕ) {ι : ℕ → Type} [∀ j, Fintype (ι j)]
    (E : (j : ℕ) → Primitive j (ι j))
    (hCl : ∀ j, 1 ≤ j → j ≤ n → IsCliffordPrimitive (E j))
    (hinv : ∀ j, 1 ≤ j → j ≤ n → IsUnit (measChannel (E j)))
    (hvar : ∀ j, 1 ≤ j → j ≤ n → ∀ ρ : Op j, WildeQIT.IsDensityOperator ρ →
      ∀ O : Op j, O.IsHermitian → snapVar (E j) ρ O ≤ CF * frobSq O)
    (N S : ℕ → ℕ) (hN : ∀ ℓ < n, 1 ≤ N ℓ) (hS : ∀ ℓ < n, 1 ≤ S ℓ)
    (choose : Matrix (Fin 2) (Fin 2) ℂ → Fin 2 → ℂ) (hchoose : IsTopEigRule choose)
    (ψ : Bits n → ℂ) (hψ : IsUnitVec ψ) :
    initExpect E choose N S ψ (fun v => 1 - ‖braket ψ v‖ ^ 2) ≤
      4 * Real.sqrt (CF + 1) * ∑ ℓ ∈ Finset.range n,
        (1 / Real.sqrt (N ℓ) + Real.sqrt (2 ^ ℓ / ((N ℓ : ℝ) * S ℓ))) := by sorry

end ShadowBootstrap

