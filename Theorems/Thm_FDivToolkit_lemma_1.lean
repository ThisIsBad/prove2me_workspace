import Definitions.Def_FDivToolkit_IsAdmissibleH
import Definitions.Def_FDivToolkit_Fh

open Filter Set
open scoped Topology ENNReal

namespace FDivToolkit

/-- Lemma 1, Kruse, Schneider & Schweizer, SSRN 3680475 (Aug 25, 2020), p.6, with the extension of
`F` to `[0, ∞)` of p.5: `F` is strictly convex, continuously differentiable and satisfies `F(1) = 0`,
`F′(1) = 0` and `lim_{y→∞} F(y)/y = ∞`; `F` is nonnegative, with minimum `0` at `1`; `F(0)` is the
limit of `F` at `0⁺` and lies in `(0, ∞]`; and if `H` is continuously differentiable with `H′(0) = 1`
then `F` is twice continuously differentiable with `F″(1) = 1`.

**Formalization Note.** Differentiability is on the open half-line `(0, ∞)`, where `F` is given
by (2). Strict convexity is stated on `(0, ∞)` and, when `F(0) < ∞`, on `[0, ∞)`; when `F(0) = ∞`,
the extended inequality is trivially strict. -/
theorem lemma_1 {H : ℝ → ℝ} (hH : IsAdmissibleH H) :
    StrictConvexOn ℝ (Ioi 0) (Fh H) ∧
    ContDiffOn ℝ 1 (Fh H) (Ioi 0) ∧
    Fh H 1 = 0 ∧
    deriv (Fh H) 1 = 0 ∧
    Tendsto (fun y => Fh H y / y) atTop atTop ∧
    (∀ y : ℝ, 0 < y → 0 ≤ Fh H y) ∧
    Tendsto (fun y => ENNReal.ofReal (Fh H y)) (𝓝[>] 0) (𝓝 (F0 H)) ∧
    0 < F0 H ∧
    (F0 H ≠ ⊤ → StrictConvexOn ℝ (Ici 0) fun y => if y = 0 then (F0 H).toReal else Fh H y) ∧
    (ContDiff ℝ 1 H → deriv H 0 = 1 →
      ContDiffOn ℝ 2 (Fh H) (Ioi 0) ∧ deriv (deriv (Fh H)) 1 = 1) := by sorry

end FDivToolkit

