import Mathlib

namespace PrefixVR

/-- **The average of the component gradients**, `(1/n) ∑ᵢ gᵢ(x)`.
Jiang, Wang, Yang, Li, Zhang, *Memory-efficient Finite-sum Optimization without Full Gradient
Refreshes* (manuscript, sha256 ed33106a…), Problem (1), p.1, and Algorithm 1, line 1, p.5: when
`gᵢ = ∇fᵢ`, this is `∇f(x)` for `f = (1/n) ∑ᵢ fᵢ`.

**Formalization Note.** The paper's components `i = 1, …, n` are `Fin n` (paper index `i` is
`i − 1`). The value is the junk `0` at `n = 0`; every algorithmic statement assumes `NeZero n`. -/
noncomputable def gradAvg {n d : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i, g i x

/-- **Condition (2): variation of component-gradient differences.**
Jiang, Wang, Yang, Li, Zhang (manuscript, sha256 ed33106a…), Assumption 3, Eq. (2), p.4:
for all `x, y ∈ ℝᵈ`,
`(1/n) ∑_{i=1}^n ‖∇fᵢ(x) − ∇fᵢ(y) − ∇f(x) + ∇f(y)‖² ≤ δ² ‖x − y‖²`.

`Variation g δ` states (2) for component maps `g i` in place of `∇fᵢ`, with `∇f` replaced by
their average `gradAvg g`.

**Formalization Note.** The space `ℝᵈ` is `EuclideanSpace ℝ (Fin d)` (Euclidean norm, p.4). The
gradients enter only through the maps `g i`; when `g i = ∇fᵢ` the average `gradAvg g` is `∇f`, so
this is exactly (2). The sign condition `δ ≥ 0` of Assumption 3 is not part of (2) and is kept in
`Assumption3`. -/
def Variation {n d : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δ : ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d),
    (n : ℝ)⁻¹ * ∑ i, ‖g i x - g i y - gradAvg g x + gradAvg g y‖ ^ 2 ≤ δ ^ 2 * ‖x - y‖ ^ 2

end PrefixVR
