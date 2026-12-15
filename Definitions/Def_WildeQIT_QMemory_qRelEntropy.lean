import Mathlib

namespace WildeQIT.QMemory

/-- **Quantum relative entropy** (Wilde, *From Classical to Quantum Shannon Theory*,
arXiv:1106.1445v8, Definitions 11.8.1–11.8.2, p. 340): for a density operator `ρ` and a positive
semi-definite `σ`, `D(ρ‖σ) ≡ Tr{ρ [log ρ − log σ]}` (11.106) if `supp(ρ) ⊆ supp(σ)` (11.107),
and `+∞` otherwise.

**Formalization Note** The value lies in `EReal` so that `+∞` is representable. The support
condition is written `ker σ ⊆ ker ρ`; since `supp(A) = ker(A)^⊥` (Definition 11.8.1), the two
inclusions are equivalent. Logarithms are base 2 (bits) via `cfc (Real.logb 2)`; because
`Real.logb 2 0 = 0`, `log σ` is the logarithm on the support of `σ`, which is the operator the
book's formula uses under (11.107). The support test is decided classically. -/
noncomputable def qRelEntropy {n : Type} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) : EReal :=
  haveI := Classical.propDecidable
  if LinearMap.ker (Matrix.toLin' σ) ≤ LinearMap.ker (Matrix.toLin' ρ) then
    (((Matrix.trace (ρ * cfc (Real.logb 2) ρ)).re
      - (Matrix.trace (ρ * cfc (Real.logb 2) σ)).re : ℝ) : EReal)
  else ⊤

end WildeQIT.QMemory
