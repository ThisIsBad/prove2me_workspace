import Mathlib
import Definitions.Def_SilverRateSC_aBeta
import Definitions.Def_SilverRateSC_etaGap
import Definitions.Def_SilverRateSC_IsTransfer
import Definitions.Def_SilverRateSC_IsLocalComponent

namespace SilverRateSC

/-- **Lemma 3.1 (Bending).** Let `κ ≥ 4`, `0 < β ≤ 1/4`, `s_i/κ ≤ 1/16`, and `η_i > 0`. There
exist a nonnegative convex `1`-smooth local hard function `Φ_i` and a threshold `ℓ_{i+1} ≥ 0`,
independent of the checkpoint stepsize `b_i`, such that `∂_YΦ_i ≤ 0` everywhere and
`Φ_i(X, Y) = 0` (`X ≤ ℓ_i`, `Y ≥ 0`), `∂_YΦ_i(X, Y) = 0` (`X ∈ ℝ`, `Y ≥ ℓ_{i+1}`). For every
`b_i > 8`, the iterations (9) with `f_j = 0` satisfy (8), and
`D_{i+1}/D_i ≥ (b_i − 8)/(c_β(a_β + s_i + 8)) η_i(1 − s_i/κ)`,
`ℓ_{i+1}/D_{i+1} ≤ 4(s_i + 2)/(b_i − 8)` (12).

Liu, Ye, *Silver Rate Is (Almost) Optimal for Gradient Descent: The Strongly Convex Case*,
arXiv:2609.26873, Lemma 3.1, p. 15 (setting of §3, pp. 13–14).

**Formalization Note** The setting of §3 is explicit: input threshold `ℓ_i ≥ 0`, incoming excess
`D_i > 0`, nonnegative gap stepsizes `hs` (the standing `h_j < κ` follows from
`s_i/κ ≤ 1/16`), `η_i = etaGap κ hs ℓ_i D_i`. `∃ Φ ℓ'` precedes `∀ b > 8`, so the component does
not depend on `b_i`. `D_{i+1}` is `outExcess …` (`Y_{m_gap+1} − ℓ_{i+1}`), with `f_j = 0`. -/
theorem lemma_3_1 (κ β ℓ D : ℝ) (hs : List ℝ) (hκ : 4 ≤ κ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 4)
    (hℓ : 0 ≤ ℓ) (hD : 0 < D) (hh : ∀ h ∈ hs, 0 ≤ h) (hsκ : hs.sum / κ ≤ 1 / 16)
    (hη : 0 < etaGap κ hs ℓ D) :
    ∃ (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (ℓ' : ℝ), 0 ≤ ℓ' ∧ IsLocalComponent Φ ℓ ∧
      IsFlatAbove Φ ℓ' ∧
      ∀ b : ℝ, 8 < b →
        IsTransfer κ Φ hs b ℓ D ℓ' (fun _ => 0) ∧
        (b - 8) / (cBeta β * (aBeta β + hs.sum + 8)) * etaGap κ hs ℓ D * (1 - hs.sum / κ) ≤
          outExcess κ Φ hs b ℓ D ℓ' (fun _ => 0) / D ∧
        ℓ' / outExcess κ Φ hs b ℓ D ℓ' (fun _ => 0) ≤ 4 * (hs.sum + 2) / (b - 8) := by sorry

end SilverRateSC

