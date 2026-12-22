import Mathlib

open Set
open scoped ENNReal

namespace FDivToolkit

/-- The divergence function `F(y) = ∫_1^y H(log z) dz` of display (2), Kruse, Schneider & Schweizer,
SSRN 3680475 (Aug 25, 2020), §2.1, p.5, for `y ∈ (0, ∞)`.

**Formalization Note.** The oriented interval integral matches footnote 4 (`∫_1^y = −∫_y^1` for
`y < 1`). Only `y > 0` is meaningful; the value at other `y` is never used. -/
noncomputable def Fh (H : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ z in (1 : ℝ)..y, H (Real.log z)

/-- `F(0) = lim_{y↓0} F(y) ∈ (0, ∞]`, Kruse, Schneider & Schweizer, SSRN 3680475 (Aug 25, 2020),
§2.1, p.5.

**Formalization Note.** `F` is decreasing on `(0, 1)`, because `F′ = H ∘ log < 0` there, so the limit
at `0⁺` is the supremum over `(0, 1)`. Milestone `lemma_1` records that this supremum is that limit.
The value lies in `ℝ≥0∞` because `F(0) = ∞` is possible for general `H`. -/
noncomputable def F0 (H : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ y ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (Fh H y)

open Classical in
/-- The extension of `F` to `[0, ∞)`, with values in `[0, ∞]` (Kruse, Schneider & Schweizer,
SSRN 3680475 (Aug 25, 2020), §2.1, p.5).

**Formalization Note.** `ENNReal.ofReal` loses nothing since `F ≥ 0` on `(0, ∞)` (Lemma 1). It is
evaluated only at `y ≥ 0`. -/
noncomputable def Fbar (H : ℝ → ℝ) (y : ℝ) : ℝ≥0∞ :=
  if y = 0 then F0 H else ENNReal.ofReal (Fh H y)

end FDivToolkit
