import Mathlib
import Definitions.Def_ConvBoundsQA_qPlus

open MeasureTheory

namespace ConvBoundsQA

/-- The integral of the positive part of the quantile in (6):
`∫_β^{β+α} (q⁺_{1−t}(μ))⁺ dt ∈ [0, ∞]`
(Blanchet, Lam, Liu, Wang, arXiv:2007.09320v5, (6), p.7). -/
noncomputable def RPos (β α : ℝ) (μ : Measure ℝ) : ENNReal :=
  ∫⁻ t in Set.Icc β (β + α), (qPlus (1 - t) μ).toENNReal

/-- The integral of the negative part of the quantile in (6):
`∫_β^{β+α} (q⁺_{1−t}(μ))⁻ dt ∈ [0, ∞]`
(Blanchet, Lam, Liu, Wang, arXiv:2007.09320v5, (6), p.7). -/
noncomputable def RNeg (β α : ℝ) (μ : Measure ℝ) : ENNReal :=
  ∫⁻ t in Set.Icc β (β + α), (-qPlus (1 - t) μ).toENNReal

/-- The integral in (6) is well defined: the positive and the negative part are not both infinite.
By p.7 this can fail only for `(β, α) = (0, 1)` (the mean, "only well defined on the set `M₁`")
(Blanchet, Lam, Liu, Wang, arXiv:2007.09320v5, p.7). -/
def RDefined (β α : ℝ) (μ : Measure ℝ) : Prop :=
  RPos β α μ ≠ ⊤ ∨ RNeg β α μ ≠ ⊤

/-- The RVaR functional (6): for `0 ⩽ β < β + α ⩽ 1`,
`R_{β,α}(μ) = (1/α) ∫_β^{β+α} q⁺_{1−t}(μ) dt`, the average of the quantile of `μ` over
`[1 − β − α, 1 − β]` (Blanchet, Lam, Liu, Wang, arXiv:2007.09320v5, §3, (6), p.7).

**Formalization Note** The value lies in `EReal` (it may be `±∞` when `β = 0` or `α + β = 1`, p.7).
The integral is the difference of the integrals of the positive and negative parts of the quantile
over `t ∈ [β, β + α]`; footnote 4 (p.7) allows `q⁺` in the integrand. When both parts are infinite
(only possible for `(β, α) = (0, 1)`, where the page leaves `R_{0,1}` undefined outside `M₁`) the
`EReal` difference `⊤ − ⊤` is `⊥`; `RDefined` excludes that case wherever it matters. The value is
used only for `α > 0`. -/
noncomputable def R (β α : ℝ) (μ : Measure ℝ) : EReal :=
  ((α⁻¹ : ℝ) : EReal) * ((RPos β α μ : EReal) - (RNeg β α μ : EReal))

/-- Expected shortfall `ES_α(μ) = R_{0,α}(μ)` (Blanchet, Lam, Liu, Wang, arXiv:2007.09320v5, p.7). -/
noncomputable def ES (α : ℝ) (μ : Measure ℝ) : EReal := R 0 α μ

/-- Left-tail expected shortfall `LES_α(μ) = R_{1−α,α}(μ)`
(Blanchet, Lam, Liu, Wang, arXiv:2007.09320v5, p.7). -/
noncomputable def LES (α : ℝ) (μ : Measure ℝ) : EReal := R (1 - α) α μ

/-- A finite family of extended reals contains no `∞ − ∞`: it does not contain both `+∞` and `−∞`,
so its sum is the unambiguous one (Blanchet, Lam, Liu, Wang, arXiv:2007.09320v5, (9), p.8 and
Lemma EC.1, p.38: "provided the right-hand side … is well defined (not `∞ − ∞`)"). -/
def NoInfMinusInf {n : ℕ} (r : Fin n → EReal) : Prop :=
  ¬ ((∃ i, r i = ⊤) ∧ (∃ j, r j = ⊥))

end ConvBoundsQA
