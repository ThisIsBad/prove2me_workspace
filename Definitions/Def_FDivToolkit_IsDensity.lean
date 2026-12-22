import Mathlib

open MeasureTheory

namespace FDivToolkit

/-- The measure on `ℝ` with density `g` with respect to Lebesgue measure.
Kruse, Schneider & Schweizer, SSRN 3680475 (Aug 25, 2020), §2.1, footnote 2, p.5: "By density we
always mean density with respect to the Lebesgue measure on ℝ."

**Formalization Note.** The paper only ever uses its distributions through their densities, so a
model is represented by a density `g`, and the distribution by `densityMeasure g`. -/
noncomputable def densityMeasure (g : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (g x)

/-- `g` is a probability density on `ℝ`: the density of a distribution η (Kruse, Schneider &
Schweizer, SSRN 3680475 (Aug 25, 2020), §2.1, p.5, and footnote 2).

**Formalization Note.** Nonnegative and measurable everywhere, with total integral `1`. Since the
Bochner integral of a non-integrable function is `0`, the equation `∫ g = 1` also forces `g` to be
integrable. -/
structure IsDensity (g : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ g x
  measurable : Measurable g
  integral_eq_one : ∫ x, g x = 1

end FDivToolkit
