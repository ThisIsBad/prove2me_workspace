import Mathlib
import Definitions.Def_SilverRateSC_repairPhi
import Definitions.Def_SilverRateSC_IsTransfer
import Definitions.Def_SilverRateSC_IsLocalComponent

namespace SilverRateSC

/-- **Lemma 3.2 (Repairing).** Let `κ > 1` and `η_i > 0`. The function `Φ_i` defined in (13) is
nonnegative, convex and `1`-smooth, with `∂_YΦ_i ≤ 0` everywhere and `Φ_i(X, Y) = 0` whenever
`X ≤ ℓ_i`, `Y ≥ 0`. For every `b_i > 0` and every sequence `f_j ≥ 0`, the iterations (9) satisfy
(8), and `D_{i+1}/D_i = (1 − 1/κ) b_i χ_i η_i / (2[2 + (κ − 1)(1 − χ_i)])`,
`ℓ_{i+1}/D_{i+1} = κ(1 − χ_i)/(b_i χ_i)` (14).

Liu, Ye, *Silver Rate Is (Almost) Optimal for Gradient Descent: The Strongly Convex Case*,
arXiv:2609.26873, Lemma 3.2, p. 16 (construction (13), p. 15; setting of §3, pp. 13–14).

**Formalization Note** The setting of §3 (p. 13) is explicit: `ℓ_i ≥ 0`, `D_i > 0` and gap
stepsizes `0 ≤ h_j < κ`. `Φ_i = repairPhi κ hs ℓ D`, `ℓ_{i+1} = repairEll κ hs ℓ D`
`= (κ − 1)(1 − χ_i)δ_H/2`, `D_{i+1} = outExcess …`. A sequence `f_j ≥ 0` is `f : ℕ → ℝ`
nonnegative (only `f_1, …, f_{m_gap+1}` are read). -/
theorem lemma_3_2 (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D) :
    IsLocalComponent (repairPhi κ hs ℓ D) ℓ ∧
      ∀ b : ℝ, 0 < b → ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) →
        IsTransfer κ (repairPhi κ hs ℓ D) hs b ℓ D (repairEll κ hs ℓ D) f ∧
        outExcess κ (repairPhi κ hs ℓ D) hs b ℓ D (repairEll κ hs ℓ D) f / D =
          (1 - 1 / κ) * b * chiGap κ hs * etaGap κ hs ℓ D /
            (2 * (2 + (κ - 1) * (1 - chiGap κ hs))) ∧
        repairEll κ hs ℓ D / outExcess κ (repairPhi κ hs ℓ D) hs b ℓ D (repairEll κ hs ℓ D) f =
          κ * (1 - chiGap κ hs) / (b * chiGap κ hs) := by sorry

end SilverRateSC

