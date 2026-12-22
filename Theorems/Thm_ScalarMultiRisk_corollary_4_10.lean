import Mathlib
import Definitions.Def_ScalarMultiRisk_StandingAssumptions
import Definitions.Def_ScalarMultiRisk_priceSetAt
import Definitions.Def_ScalarMultiRisk_phiS
import Definitions.Def_ScalarMultiRisk_Api
import Definitions.Def_ScalarMultiRisk_payoffImage
import Definitions.Def_ScalarMultiRisk_IsEssInf

open MeasureTheory

namespace ScalarMultiRisk

/-- **Corollary 4.10.** arXiv:1807.10694v5, Corollary 4.10, p.22. For `S ∈ 𝒮_t` and `Z ∈ L∞(ℝ)`:
(1) `φ^S_t(Z) = ess inf{m ∈ L∞_t(ℝ) | Z + m ∈ S_T^T A^π_t}`;
(2) `φ^S_t(Z) = ess sup_{ℚ ∈ 𝒬^e(S)} (−β_t(ℚ,S) − 𝔼^ℚ[Z | F_t])`. -/
theorem corollary_4_10 {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} [NeZero d]
    (A : Market Ω T d) (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ)
    (hρ : StandingAssumptions A ρ)
    {t : Fin (T + 1)} {S : Fin (T + 1) → Ω → Fin d → ℝ} (hS : S ∈ priceSetAt A ρ t)
    {Z : Ω → ℝ} (hZ : Z ∈ LinftyFull A.toFilteredSpace (Fin.last T)) :
    IsEssInf A.P
      (fun m : {m : Ω → ℝ // m ∈ LinftyFull A.toFilteredSpace t ∧
          Z + m ∈ payoffImage A.P (S (Fin.last T)) (Api A ρ S t)} =>
        fun ω => (m.1 ω : EReal))
      (phiS A ρ S t Z) ∧
    CondConvexRisk.Representation.IsEssSup A.P
      (fun Q : Qe A S => dualTerm A ρ S t Q.1 Z) (phiS A ρ S t Z) := by sorry

end ScalarMultiRisk

