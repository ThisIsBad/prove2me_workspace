import Mathlib
import Definitions.Def_SilverRateSC_bridgePhi
import Definitions.Def_SilverRateSC_IsTransfer
import Definitions.Def_SilverRateSC_IsLocalComponent

namespace SilverRateSC

/-- **Lemma 3.3 (Bridging).** Let `κ ≥ 4`, `s_i/κ ≤ 1/16`, and `η_i > 0`. The bridging function
`Φ_i` is nonnegative, convex and `1`-smooth, with `∂_YΦ_i ≤ 0` everywhere and `Φ_i(X, Y) = 0`
whenever `X ≤ ℓ_i`, `Y ≥ 0`. Moreover, `∂_YΦ_i(X, Y) = 0` for all `X ∈ ℝ`, `Y ≥ ℓ_{i+1}`. For
every `b_i > 4` and every sequence `f_j ≥ 0`, the iterations (9) satisfy (8), and
`D_{i+1}/D_i ≥ (1/4) η_i (b_i − 4)/(s_i + 2)`, `ℓ_{i+1}/D_{i+1} ≤ 2(s_i + 2)/(b_i − 4)`. With the
same `ℓ_i, D_i`, stepsizes and sequence `f_j ≥ 0`, the bridge and the Huber repair component of
§3.2 follow the same trajectory through the checkpoint update.

Liu, Ye, *Silver Rate Is (Almost) Optimal for Gradient Descent: The Strongly Convex Case*,
arXiv:2609.26873, Lemma 3.3, p. 16 (construction §3.3, p. 16; setting of §3, pp. 13–14).

**Formalization Note** `Φ_i = bridgePhi κ hs ℓ D`, `ℓ_{i+1} = bridgeEll κ hs ℓ D = D_i η_i/2`,
`D_{i+1} = outExcess …`; `ℓ_i ≥ 0`, `D_i > 0` and `h_j ≥ 0` are the setting of §3 (`h_j < κ`
follows from `s_i/κ ≤ 1/16`). The last sentence is the equality of the two trajectories (9) at
every step `0 ≤ j ≤ m_gap + 1`; it is stated for every checkpoint stepsize `b`, every sequence
`f ≥ 0`. -/
theorem lemma_3_3 (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 4 ≤ κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h) (hsκ : hs.sum / κ ≤ 1 / 16) (hη : 0 < etaGap κ hs ℓ D) :
    IsLocalComponent (bridgePhi κ hs ℓ D) ℓ ∧ IsFlatAbove (bridgePhi κ hs ℓ D) (bridgeEll κ hs ℓ D) ∧
      (∀ b : ℝ, 4 < b → ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) →
        IsTransfer κ (bridgePhi κ hs ℓ D) hs b ℓ D (bridgeEll κ hs ℓ D) f ∧
        1 / 4 * etaGap κ hs ℓ D * ((b - 4) / (hs.sum + 2)) ≤
          outExcess κ (bridgePhi κ hs ℓ D) hs b ℓ D (bridgeEll κ hs ℓ D) f / D ∧
        bridgeEll κ hs ℓ D / outExcess κ (bridgePhi κ hs ℓ D) hs b ℓ D (bridgeEll κ hs ℓ D) f ≤
          2 * (hs.sum + 2) / (b - 4)) ∧
      ∀ b : ℝ, ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) → ∀ j ≤ hs.length + 1,
        localIter κ (bridgePhi κ hs ℓ D) (hs ++ [b]) f !₂[ℓ + D, 0] j =
          localIter κ (repairPhi κ hs ℓ D) (hs ++ [b]) f !₂[ℓ + D, 0] j := by sorry

end SilverRateSC

