import Mathlib
import Definitions.Def_ScalarMultiRisk_StandingAssumptions
import Definitions.Def_ScalarMultiRisk_priceSetAt
import Definitions.Def_ScalarMultiRisk_phiS
import Definitions.Def_ScalarMultiRisk_ApiStep
import Definitions.Def_ScalarMultiRisk_AphiStep
import Definitions.Def_ScalarMultiRisk_betaStep
import Definitions.Def_ScalarMultiRisk_payoffImage
import Definitions.Def_ScalarMultiRisk_IsEssInf

open MeasureTheory

namespace ScalarMultiRisk

/-- **Corollary 4.11.** arXiv:1807.10694v5, Corollary 4.11, p.23. For `S ∈ 𝒮_t` and `t < s`, the
restriction `φ^S_{t,s}` of `φ^S_t` to `L∞_s(ℝ)` has
(1) acceptance set `A^φ_{t,s} = S_s^T A^π_{t,s}`, and so the primal representation
`φ^S_{t,s}(Z) = ess inf{m ∈ L∞_t(ℝ) | Z + m ∈ S_s^T A^π_{t,s}}`;
(2) minimal penalty `ess sup_{Z ∈ A^φ_{t,s}} −𝔼^ℚ[Z | F_t] = β^S_{t,s}(ℚ)` for any
`ℚ ∈ 𝒬^e(S)`. -/
theorem corollary_4_11 {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} [NeZero d]
    (A : Market Ω T d) (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ)
    (hρ : StandingAssumptions A ρ)
    {t s : Fin (T + 1)} (hts : t < s)
    {S : Fin (T + 1) → Ω → Fin d → ℝ} (hS : S ∈ priceSetAt A ρ t) :
    AphiStep A ρ S t s = payoffImage A.P (S s) (ApiStep A ρ S t s) ∧
    (∀ Z ∈ (LinftyFull A.toFilteredSpace s : Set (Ω → ℝ)),
      IsEssInf A.P
        (fun m : {m : Ω → ℝ // m ∈ LinftyFull A.toFilteredSpace t ∧
            Z + m ∈ payoffImage A.P (S s) (ApiStep A ρ S t s)} =>
          fun ω => (m.1 ω : EReal))
        (phiS A ρ S t Z)) ∧
    (∀ Q ∈ Qe A S,
      CondConvexRisk.Representation.IsEssSup A.P
        (fun Z : AphiStep A ρ S t s => fun ω => ((-(Q[Z.1 | A.F t] ω) : ℝ) : EReal))
        (betaStep A ρ S t s Q)) := by sorry

end ScalarMultiRisk

