import Mathlib
import Definitions.Def_WassChanceCvx_Supplement_ellipBall

open MeasureTheory Matrix

namespace WassChanceCvx.Supplement

/-- **The feasible region `𝒳^o_T` of the two-sided (O-CC) with LHS uncertainty.**
Shen, Jiang, arXiv:2111.02486v2, §5.2, p.20: "`𝒳^o_T := {(x, ℓ, u) ∈ ℝⁿ × ℝ₋ × ℝ₊ : sup_{ℚ∈𝒫} ℚ[ℓ ≤ xᵀξ ≤ u] ≥ 1 − ϵ}`."

`twoSidedOptimisticSet Sig P δ ϵ` is the set of `(x, ℓ, u)` with `ℓ ≤ 0 ≤ u` and
`sup_{ℚ ∈ 𝒫} ℚ{ξ : ℓ ≤ xᵀξ ≤ u} ≥ 1 − ϵ`, `𝒫 = ellipBall Sig δ P` (Assumption 1).

**Formalization Note.** `ℝ₋ × ℝ₊` is written `ℓ ≤ 0 ∧ 0 ≤ u`. The supremum is taken in
`[0, ∞]`. -/
def twoSidedOptimisticSet {n : ℕ} (Sig : Matrix (Fin n) (Fin n) ℝ) (P : Measure (Fin n → ℝ))
    (δ ϵ : ℝ) : Set ((Fin n → ℝ) × ℝ × ℝ) :=
  {p | p.2.1 ≤ 0 ∧ 0 ≤ p.2.2 ∧ ENNReal.ofReal (1 - ϵ) ≤
    ⨆ Q ∈ ellipBall Sig δ P, Q {ξ | p.2.1 ≤ p.1 ⬝ᵥ ξ ∧ p.1 ⬝ᵥ ξ ≤ p.2.2}}

end WassChanceCvx.Supplement
