import Mathlib

open MeasureTheory
open scoped MatrixOrder
open Matrix

namespace WassChanceCvx.Supplement

/-- **The one-dimensional law `ℙ₀` of `R · e₁ᵀU_n`.**
Shen, Jiang, arXiv:2111.02486v2, §3.2, p.10: "since `ℙ` is elliptical, it is identically distributed as `R · Σ^{1/2}U_n` for
a nonnegative random variable `R` and an `n`-dimensional random vector `U_n` uniformly distributed
on the unit sphere `S^{n−1}` of `ℝⁿ` (see Remark 3 in Appendix A). We denote by `ℙ₀` the
probability measure induced by `R · e₁ᵀU_n`."

`refLaw0 Sig P` is the law under `P` of the first coordinate of `Σ^{−1/2} ξ`.

**Formalization Note.** If `ξ = R · Σ^{1/2}U_n` then `Σ^{−1/2}ξ = R · U_n`, whose first coordinate
is `R · e₁ᵀU_n`; so `ℙ₀` is the push-forward of `P` under `ξ ↦ (Σ^{−1/2}ξ)₁`. `Σ^{1/2}` is
`CFC.sqrt Sig`. The dimension is positive (`NeZero n`), so that `e₁` exists. -/
noncomputable def refLaw0 {n : ℕ} [NeZero n] (Sig : Matrix (Fin n) (Fin n) ℝ)
    (P : Measure (Fin n → ℝ)) : Measure ℝ :=
  P.map (fun ξ => ((CFC.sqrt Sig)⁻¹ *ᵥ ξ) 0)

end WassChanceCvx.Supplement
