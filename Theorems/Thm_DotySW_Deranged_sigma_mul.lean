import Mathlib
import Definitions.Def_DotySW_Deranged_sigma

namespace DotySW.Deranged

open WalledBrauer.Blocks

/-- **`σ` is a representation of `B^{(n)}_{r,s}` on `V^{r,s}`.**
Doty, *New versions of Schur-Weyl duality*, arXiv:0704.1877v1, §3.4, unnumbered and Eq. (13), p. 9.

`σ` is multiplicative and unital, and on diagrams this is the rule
`σ(D₁) σ(D₂) = n^{δ(D₁,D₂)} σ(D₁ ∘ D₂)`.

**Formalization Note** No hypothesis on `n`, `r`, `s`. Conventions as in `diagOp`: top row = output,
`D₁` stacked over `D₂`. -/
theorem sigma_mul (n r s : ℕ) :
    (∀ x y : WB n r s, sigma n r s (x * y) = sigma n r s x * sigma n r s y) ∧
    sigma n r s 1 = 1 ∧
    ∀ D₁ D₂ : WalledDiagram r s,
      diagOp n D₁ * diagOp n D₂ =
        (n : ℂ) ^ loops D₁.1 D₂.1 • diagOp n (WalledDiagram.comp D₁ D₂) := by sorry

end DotySW.Deranged

