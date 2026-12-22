import Mathlib
import Definitions.Def_ScalarMultiRisk_StandingAssumptions
import Definitions.Def_ScalarMultiRisk_priceSetStar
import Definitions.Def_ScalarMultiRisk_ApiStep
import Definitions.Def_ScalarMultiRisk_AphiStep
import Definitions.Def_ScalarMultiRisk_Gamma
import Definitions.Def_ScalarMultiRisk_payoffImage

open MeasureTheory Pointwise

namespace ScalarMultiRisk

/-- **Lemma 4.18.** arXiv:1807.10694v5, Lemma 4.18, pp.25–26. For `S ∈ 𝒮*` and `0 ≤ t ≤ s ≤ T`:
(1) if `D ⊆ L∞_s(ℝ^d)` and `D + Γ_s(S_s) ⊆ D`, then `X ∈ D + A^π_s` if and only if
`−π^S_s(X) ∈ S_s^T D`;
(2) `A^φ_{t,s} + A^φ_s = S_T^T [A^π_{t,s} + A^π_s]`.

**Formalization Note.** The sums are pointwise sums of the function sets. All the sets are closed
under a.e. modification, so this is the Minkowski sum of the classes. -/
theorem lemma_4_18 {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} [NeZero d]
    (A : Market Ω T d) (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ)
    (hρ : StandingAssumptions A ρ)
    {S : Fin (T + 1) → Ω → Fin d → ℝ} (hS : S ∈ priceSetStar A ρ)
    {t s : Fin (T + 1)} (hts : t ≤ s) :
    (∀ D : Set (Ω → Fin d → ℝ), D ⊆ LinftyFull A.toFilteredSpace s →
      D + Gamma A.toFilteredSpace S s ⊆ D →
      ∀ X ∈ LinftyFull A.toFilteredSpace (Fin.last T),
        (X ∈ D + Api A ρ S s ↔
          ∃ Y ∈ D, (fun ω => ((payoff (S s) Y ω : ℝ) : EReal)) =ᵐ[A.P]
            fun ω => -piS A ρ S s X ω)) ∧
    AphiStep A ρ S t s + Aphi A ρ S s =
      payoffImage A.P (S (Fin.last T)) (ApiStep A ρ S t s + Api A ρ S s) := by sorry

end ScalarMultiRisk

