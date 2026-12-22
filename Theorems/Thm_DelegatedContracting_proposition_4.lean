import Mathlib
import Definitions.Def_DelegatedContracting_Efficiency

namespace DelegatedContracting

open MeasureTheory

/-- **Proposition 4** (Thereze and Vaidya, Delegated Contracting, arXiv:2508.19326v2,
Proposition 4, p. 21 (PDF 22)), corrected. Suppose ownership is symmetric: `r₁ = r₂ = 1/2`. If
`F₂` is a mean-preserving spread of `F₁`, then Player 1 is the optimal delegate.

**Formalization Note.**
* Correction: the printed hypothesis "`F₁` is a mean-preserving spread of `F₂`" is reversed. The
  proof (PDF 39) assumes `F₁ ⪯ F₂` in the mean-preserving-spread order (`IF₁ ≤ IF₂`, `µ₁ = µ₂`, so
  `F₂` is the spread) and concludes that delegating to 1 is cheaper; the text (PDF 22) says a more
  dispersed *agent* lowers the subsidy. Counterexample to the printed direction: `F₁` uniform,
  `F₂` triangular on `[0,1]` (`F₁` is a spread of `F₂`); by the subsidy formula of the proof,
  delegate 1 needs `1/6 − 1/8 = 1/24` more expected subsidy than delegate 2 (DISPROOF.md).
* Types live in `[0,1]` with laws having densities and full support; `IsMeanPreservingSpread`
  is equal means and ordered integral CDFs; "optimal delegate" compares the minimal expected
  subsidies of efficient implementation through delegation (weak inequality).
-/
theorem proposition_4 (ν₁ ν₂ : MeasureTheory.Measure unitInterval)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (f₁ f₂ : ℝ → ℝ)
    (hf₁ : HasDensity ν₁ f₁) (hf₂ : HasDensity ν₂ f₂)
    (hs₁ : HasFullSupport ν₁) (hs₂ : HasFullSupport ν₂)
    (hmps : IsMeanPreservingSpread ν₂ ν₁) :
    player1OptimalDelegate ν₁ ν₂ (1 / 2) (1 / 2) := by sorry

end DelegatedContracting

