import Mathlib
import Definitions.Def_Arxiv1810_02867_Basic

open MeasureTheory Matrix

namespace Arxiv1810_02867

theorem correlation_reciprocity (ω : ℝ) (G : GaussDomain) (SA SB : FreqState)
    (hA : FreqEqs ω SA G.D) (hB : FreqEqs ω SB G.D) (hregA : SA.Regular) (hregB : SB.Regular)
    (hsymA : ∀ x r s, SA.beta x r s = SA.beta x s r)
    (hsymB : ∀ x r s, SB.beta x r s = SB.beta x s r) :
    ∫ x, ∑ r, (starRingEnd ℂ (SA.P x) * SB.Q x r + starRingEnd ℂ (SA.Q x r) * SB.P x) *
        (G.normal x r : ℂ) ∂G.sigma =
      Complex.I * ω * ∫ x in G.D, (((SB.alpha x - SA.alpha x : ℝ) : ℂ) * starRingEnd ℂ (SA.P x) *
          SB.P x + ∑ r, ∑ s, ((SB.beta x r s - SA.beta x r s : ℝ) : ℂ) *
            starRingEnd ℂ (SA.Q x r) * SB.Q x s) +
      Complex.I * ω * ∫ x in G.D, ∑ r, ((SB.gamma x r - SA.gamma x r : ℝ) : ℂ) *
          (starRingEnd ℂ (SA.P x) * SB.Q x r + starRingEnd ℂ (SA.Q x r) * SB.P x) +
      ∫ x in G.D, (∑ r, (starRingEnd ℂ (SA.C x r) * SB.Q x r + starRingEnd ℂ (SA.Q x r) * SB.C x r) +
          starRingEnd ℂ (SA.P x) * SB.B x + starRingEnd ℂ (SA.B x) * SB.P x) := by sorry

end Arxiv1810_02867

