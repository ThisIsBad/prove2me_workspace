import Mathlib
import Definitions.Def_PricingStars_Model

namespace PricingStars

/-- Corollary 1 (Stenzel–Wolf–Schmidt, Pricing for the Stars, CRC TR 224 DP No. 143 (Jan 2020),
pp.14–15 (PDF 16–17); proof p.26 (PDF 28)). Fix a seller of type `θ > −1`, `δ ∈ (0,1)` and
`κ ∈ [0,1)`. The long-run rating and price exist as functions `Ψ̃(σ)`, `p̃(σ)` of the sensitivity
`σ` on the admissible set `S(κ)`, and for every such pair, at every `σ ∈ S(κ)` (derivatives within
`S(κ)`):
(a) `dp̃/dσ > 0` when `κ < 1/2` and `dp̃/dσ < 0` when `κ > 1/2`;
(b) `dC̃S/dσ < 0` when `κ < 1/2` and `dC̃S/dσ > 0` when `κ > 1/2`, where `C̃S(σ)` is the long-run
    consumer surplus at `(Ψ̃(σ), p̃(σ))`;
(c) `dπ̃/dσ > 0` when `κ ≠ 1/2`, where `π̃(σ) = p̃ · q(Ψ̃, p̃)`;
(d) `Ψ̃` is increasing on `S(κ)`, with `dΨ̃/dσ > 0` and strictly increasing when `κ ≠ 1/2`.

**Formalization Note** The long-run objects are the limits along the optimal plans of the seller's
problem (`IsLongRunOutcome`), never the closed forms (28)–(29). "Otherwise" in (a)–(b) is read as
`κ > 1/2`: at `κ = 1/2` the long-run rating, price and surplus do not depend on `σ`. The point
`(κ, σ) = (1/2, 1)`, where no long-run limit exists, is outside `S(κ)`. At `σ = 1` (for
`κ < 1/2`) the derivative is one-sided. -/
theorem corollary_1 (θ δ κ : ℝ) (hθ : -1 < θ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ0 : 0 ≤ κ)
    (hκ1 : κ < 1) :
    (∃ Ψf pf : ℝ → ℝ, ∀ σ ∈ admissibleSet κ, IsLongRunOutcome θ δ κ σ (Ψf σ) (pf σ)) ∧
    ∀ Ψf pf : ℝ → ℝ, (∀ σ ∈ admissibleSet κ, IsLongRunOutcome θ δ κ σ (Ψf σ) (pf σ)) →
      (∀ σ ∈ admissibleSet κ,
        (κ < 1 / 2 → ∃ D, HasDerivWithinAt pf D (admissibleSet κ) σ ∧ 0 < D) ∧
        (1 / 2 < κ → ∃ D, HasDerivWithinAt pf D (admissibleSet κ) σ ∧ D < 0) ∧
        (κ < 1 / 2 → ∃ D, HasDerivWithinAt (fun s => longRunCS θ κ (Ψf s) (pf s)) D
          (admissibleSet κ) σ ∧ D < 0) ∧
        (1 / 2 < κ → ∃ D, HasDerivWithinAt (fun s => longRunCS θ κ (Ψf s) (pf s)) D
          (admissibleSet κ) σ ∧ 0 < D) ∧
        (κ ≠ 1 / 2 → ∃ D, HasDerivWithinAt (fun s => longRunProfit κ (Ψf s) (pf s)) D
          (admissibleSet κ) σ ∧ 0 < D) ∧
        (κ ≠ 1 / 2 → ∃ D, HasDerivWithinAt Ψf D (admissibleSet κ) σ ∧ 0 < D)) ∧
      MonotoneOn Ψf (admissibleSet κ) ∧
      (κ ≠ 1 / 2 → StrictMonoOn Ψf (admissibleSet κ)) := by sorry

end PricingStars

