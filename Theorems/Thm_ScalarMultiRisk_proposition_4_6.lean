import Mathlib
import Definitions.Def_ScalarMultiRisk_StandingAssumptions
import Definitions.Def_ScalarMultiRisk_priceSet
import Definitions.Def_ScalarMultiRisk_NoArbitrage
import Definitions.Def_ScalarMultiRisk_piS
import Definitions.Def_ScalarMultiRisk_riskAcceptance
import Definitions.Def_ScalarMultiRisk_IsConditionalCone

open MeasureTheory

namespace ScalarMultiRisk

/-- **Proposition 4.6 (corrected: the last sentence).** arXiv:1807.10694v5, Proposition 4.6, p.20.
For `S ∈ 𝒮` satisfying (NA), `π^S_t` is cash invariant by `S_tᵀ m`, monotone in `S_T^T X`,
conditionally convex and value consistent. If `A_t` is a conditional cone it is positively
homogeneous.

**Formalization Note.** The last sentence as printed fails at `λ = 0` where `π^S_t(0) = −∞`; it
is stated on `{λ > 0} ∪ {π^S_t(0) > −∞}`. `EReal` arithmetic: `−∞ − r = −∞` and `0 · (−∞) = 0`;
items 1 and 3 hold in this arithmetic because `{π^S_t(X) = −∞}` does not depend on `X`. -/
theorem proposition_4_6 {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} [NeZero d]
    (A : Market Ω T d) (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ)
    (hρ : StandingAssumptions A ρ)
    {S : Fin (T + 1) → Ω → Fin d → ℝ} (hS : S ∈ priceSet A) (hNA : NoArbitrage A.toFilteredSpace S)
    (t : Fin (T + 1)) :
    (∀ X ∈ LinftyFull A.toFilteredSpace (Fin.last T), ∀ m ∈ LinftyFull A.toFilteredSpace t,
      piS A ρ S t (X + m) =ᵐ[A.P] fun ω => piS A ρ S t X ω - ((payoff (S t) m ω : ℝ) : EReal)) ∧
    (∀ X ∈ LinftyFull A.toFilteredSpace (Fin.last T),
      ∀ Y ∈ LinftyFull A.toFilteredSpace (Fin.last T),
      (∀ᵐ ω ∂A.P, payoff (S (Fin.last T)) Y ω ≤ payoff (S (Fin.last T)) X ω) →
        piS A ρ S t X ≤ᵐ[A.P] piS A ρ S t Y) ∧
    (∀ X ∈ LinftyFull A.toFilteredSpace (Fin.last T),
      ∀ Y ∈ LinftyFull A.toFilteredSpace (Fin.last T),
      ∀ l ∈ Linfty A.toFilteredSpace t (fun _ => Set.Icc (0 : ℝ) 1),
        piS A ρ S t (fun ω => l ω • X ω + (1 - l ω) • Y ω) ≤ᵐ[A.P]
          fun ω => (l ω : EReal) * piS A ρ S t X ω +
            ((1 - l ω : ℝ) : EReal) * piS A ρ S t Y ω) ∧
    (∀ X ∈ LinftyFull A.toFilteredSpace (Fin.last T),
      piS A ρ S t X =ᵐ[A.P]
        piS A ρ S t fun ω => payoff (S (Fin.last T)) X ω • QKPSDP.e1 d) ∧
    (IsConditionalCone A.toFilteredSpace t (riskAcceptance A ρ t) →
      ∀ X ∈ LinftyFull A.toFilteredSpace (Fin.last T),
      ∀ l ∈ Linfty A.toFilteredSpace t (fun _ => Set.Ici (0 : ℝ)),
        ∀ᵐ ω ∂A.P, (0 < l ω ∨ ⊥ < piS A ρ S t 0 ω) →
          piS A ρ S t (fun ω' => l ω' • X ω') ω = (l ω : EReal) * piS A ρ S t X ω) := by sorry

end ScalarMultiRisk

