import Mathlib

namespace DelegatedContracting

/-!
# Type distributions on `[0,1]`

Thereze and Vaidya, *Delegated Contracting*, arXiv:2508.19326v2, Sections 3.1–3.3
(pp. 11, 17, 21, 23; PDF 12, 18, 22, 24): types in `[0,1]` drawn from a CDF with a density, its
mean `µ = ∫ v dF(v)`, the integral CDF `IF(x) = ∫₀ˣ F(v) dv` (p. 18) and the mean-preserving
spread (p. 21; read as in the proof, PDF 39).

**Formalization Note.**
* A type law is a measure `ν` on the subtype `unitInterval = [0,1]`; its CDF is
  `cdf ν x = ν{θ ≤ x}` (as a real number).
* "`F` has density `f`" is `F(x) = ∫₀ˣ f` for `x ∈ [0,1]` with `f ≥ 0` there (so `F(0) = 0`).
  "Full support" on `[0,1]` is strict monotonicity of the CDF on `[0,1]`, i.e. every
  subinterval has positive probability.
* The paper does not define a mean-preserving spread; its proof of Proposition 4 (PDF 39) uses
  "equal means and `IF ≥ IH` on `[0,1]`" (the convex order), which is the definition here.
-/

open MeasureTheory

/-- The CDF of a type law on `[0,1]`: `F(x) = ν{θ ≤ x}`. -/
noncomputable def cdf (ν : Measure unitInterval) (x : ℝ) : ℝ :=
  (ν {θ : unitInterval | (θ : ℝ) ≤ x}).toReal

/-- The mean `µ = ∫ v dF(v)` (p. 18). -/
noncomputable def mean (ν : Measure unitInterval) : ℝ :=
  ∫ θ, (θ : ℝ) ∂ν

/-- The integral CDF `IF(x) = ∫₀ˣ F(v) dv` (p. 18). -/
noncomputable def integralCdf (ν : Measure unitInterval) (x : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..x, cdf ν v

/-- `f` is a density of `ν` on `[0,1]`: `f ≥ 0` on `[0,1]` and `F(x) = ∫₀ˣ f` for `x ∈ [0,1]`. -/
def HasDensity (ν : Measure unitInterval) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, cdf ν x = ∫ t in (0 : ℝ)..x, f t

/-- `ν` has full support on `[0,1]`: its CDF is strictly increasing on `[0,1]`. -/
def HasFullSupport (ν : Measure unitInterval) : Prop :=
  StrictMonoOn (cdf ν) (Set.Icc 0 1)

/-- `νF` is a mean-preserving spread of `νH` (convex order, as used on PDF 39): equal means and
`IH ≤ IF` on `[0,1]`. -/
def IsMeanPreservingSpread (νF νH : Measure unitInterval) : Prop :=
  mean νF = mean νH ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, integralCdf νH x ≤ integralCdf νF x

end DelegatedContracting
