import Mathlib
import Definitions.Def_ZOGlobalLB_lipConst

open scoped ENNReal

namespace ZOGlobalLB

/-- The Euclidean space `ℝᵈ` with its Euclidean norm (Section 2, p.4: "Norms are Euclidean"). -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- **Population mean** `f = |Ξ|⁻¹ Σ_{ξ ∈ Ξ} f_ξ` of a finite family of sample functions.
arXiv:2610.19652, Section 2, p.4.

**Formalization Note.** The finite label set `Ξ` is `Fin n`; the sample functions are
`F : Fin n → ℝᵈ → ℝ`. -/
noncomputable def popMean {d n : ℕ} (F : Fin n → E d → ℝ) (x : E d) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, F i x

/-- **The admissible class (2).** Xia, Yuan, arXiv:2610.19652, Section 2, p.4, display (2):
`Ξ` finite, `f = |Ξ|⁻¹ Σ_ξ f_ξ` on `ℝᵈ`, initial point `0`, and
`inf f > -∞`, `f(0) - inf f ≤ Δ`, `Lip(∇f) ≤ H`, `|Ξ|⁻¹ Σ_ξ Lip(f_ξ)² ≤ L₀²`.

**Formalization Note.**
* `Ξ = Fin n` with `0 < n` (a finite family is nonempty, since `|Ξ|⁻¹` appears).
* `Lip(∇f) ≤ H` is written as differentiability of `f` plus `lipConst (gradient f) ≤ H`:
  Mathlib's `gradient` is `0` where `f` is not differentiable, so differentiability must be
  stated for `∇f` to be the gradient.
* `inf f > -∞` is `BddBelow (range f)`, which makes the real infimum `⨅ x, f x` the true one.
* Lipschitz constants are `lipConst`, valued in `ℝ≥0∞`, so a non-Lipschitz `f_ξ` makes the
  moment `⊤` and the family inadmissible. The sample functions need not be differentiable or
  measurable; nothing beyond (2) is required. -/
def Admissible {d n : ℕ} (Δ H L₀ : ℝ) (F : Fin n → E d → ℝ) : Prop :=
  0 < n ∧
  Differentiable ℝ (popMean F) ∧
  BddBelow (Set.range (popMean F)) ∧
  popMean F 0 - ⨅ x, popMean F x ≤ Δ ∧
  lipConst (gradient (popMean F)) ≤ ENNReal.ofReal H ∧
  (n : ℝ≥0∞)⁻¹ * ∑ i, lipConst (F i) ^ 2 ≤ ENNReal.ofReal (L₀ ^ 2)

end ZOGlobalLB
