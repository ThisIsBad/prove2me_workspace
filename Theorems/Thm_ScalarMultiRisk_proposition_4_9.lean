import Mathlib
import Definitions.Def_ScalarMultiRisk_StandingAssumptions
import Definitions.Def_ScalarMultiRisk_priceSetAt
import Definitions.Def_ScalarMultiRisk_phiReal
import Definitions.Def_ScalarMultiRisk_IsScalarRisk
import Definitions.Def_ScalarMultiRisk_IsCoherent
import Definitions.Def_ScalarMultiRisk_riskAcceptance
import Definitions.Def_ScalarMultiRisk_IsConditionalCone
import Definitions.Def_ScalarMultiRisk_payoff

open MeasureTheory

namespace ScalarMultiRisk

/-- **Proposition 4.9.** arXiv:1807.10694v5, Proposition 4.9, p.22. For `S ∈ 𝒮_t`, the map
`φ^S_t(Z) := π^S_t(Z e₁)` is real valued a.s. and a convex univariate scalar risk measure, coherent
if `A_t` is a conditional cone, and `π^S_t(X) = φ^S_t(S_T^T X)` for any `X ∈ L∞(ℝ^d)`. -/
theorem proposition_4_9 {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} [NeZero d]
    (A : Market Ω T d) (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ)
    (hρ : StandingAssumptions A ρ)
    {t : Fin (T + 1)} {S : Fin (T + 1) → Ω → Fin d → ℝ} (hS : S ∈ priceSetAt A ρ t) :
    (∀ Z ∈ (LinftyFull A.toFilteredSpace (Fin.last T) : Set (Ω → ℝ)),
      phiS A ρ S t Z =ᵐ[A.P] fun ω => (phiReal A ρ S t Z ω : EReal)) ∧
    IsScalarRisk A.toFilteredSpace t (1 : ℝ) (phiReal A ρ S t) ∧
    (IsConditionalCone A.toFilteredSpace t (riskAcceptance A ρ t) →
      IsCoherent A.toFilteredSpace t (phiReal A ρ S t)) ∧
    (∀ X ∈ LinftyFull A.toFilteredSpace (Fin.last T),
      piS A ρ S t X =ᵐ[A.P] phiS A ρ S t (payoff (S (Fin.last T)) X)) := by sorry

end ScalarMultiRisk

