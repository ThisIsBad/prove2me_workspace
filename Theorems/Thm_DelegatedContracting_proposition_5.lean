import Mathlib
import Definitions.Def_DelegatedContracting_Efficiency

namespace DelegatedContracting

open MeasureTheory

/-- **Proposition 5** (Thereze and Vaidya, Delegated Contracting, arXiv:2508.19326v2,
Proposition 5, p. 21 (PDF 22)), corrected. Suppose `r₁ < r₂` and both players' values are drawn
according to `F` with density `f`. If `f` is increasing (decreasing), then 1 (2) is the optimal
delegate. Moreover, if the designer can jointly design the contract space and the distribution of
initial ownership, the optimal ownership share of the delegate is `r = F(µ)`.

**Formalization Note.**
* Correction (typo): the printed share `F⁻¹(µ)` is replaced by `F(µ)`. The proof's first-order
  condition (PDF 40) is `0 = V'(r) = F⁻¹(r) − µ`, whose solution is `r = F(µ)`; `F⁻¹(µ)` is a
  value, not a share. `V` is strictly convex (`F⁻¹` strictly increasing under full support), so
  `F(µ)` is the unique minimizer; both optimality and uniqueness are stated.
* The partnership constraint `r₁ + r₂ = 1` is the standing assumption of this part of Section 3.2
  ("We focus on the partnership setting", PDF 21; the proof uses `rᵢ + r₋ᵢ = 1`, PDF 39). In the
  joint-design clause the delegate's share `r` ranges over `[0,1]` with the agent holding `1 − r`.
* "Increasing"/"decreasing" density are read weakly (`MonotoneOn`/`AntitoneOn` on `[0,1]`),
  which covers the strict reading.
-/
theorem proposition_5 (ν : MeasureTheory.Measure unitInterval) [IsProbabilityMeasure ν]
    (f : ℝ → ℝ) (hf : HasDensity ν f) (hs : HasFullSupport ν)
    (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) (hpart : r₁ + r₂ = 1) :
    (MonotoneOn f (Set.Icc 0 1) → player1OptimalDelegate ν ν r₁ r₂) ∧
    (AntitoneOn f (Set.Icc 0 1) → player2OptimalDelegate ν ν r₁ r₂) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) 1,
      minExpectedSubsidy ν ν (cdf ν (mean ν)) (1 - cdf ν (mean ν)) ≤
        minExpectedSubsidy ν ν r (1 - r)) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) 1,
      minExpectedSubsidy ν ν r (1 - r) ≤
          minExpectedSubsidy ν ν (cdf ν (mean ν)) (1 - cdf ν (mean ν)) →
        r = cdf ν (mean ν)) := by sorry

end DelegatedContracting

