import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Information100_P04
import Definitions.Def_BoundEntPPT_localOutput
open scoped Matrix ComplexOrder

namespace BoundEntPPT

/-- M. Horodecki, P. Horodecki, R. Horodecki, *Mixed-state entanglement and distillation: is there
a "bound" entanglement in nature?*, arXiv:quant-ph/9801069v1, p.2, last paragraph, and p.4, footnote [20]: "This means nothing but that any
action of type (4) on ϱ (including collecting N pairs) preserves positivity of partial
transposition. This result can be generalized [20]: any action of the form
1/M Σ_i A_i ⊗ B_i ϱ^{⊗N} A_i† ⊗ B_i† producing an arbitrary two-component system (not
necessarily 2 × 2 one) preserves positivity of partial transposition."

If `ρ^{T_B} ⪰ 0`, then for every `N` and every finite family `(A_i, B_i)` of operators from
`H_A^{⊗N}`, `H_B^{⊗N}` into arbitrary finite-dimensional `K`, `L`, the output
`σ = Σ_i (A_i ⊗ B_i) ρ^{⊗N} (A_i ⊗ B_i)†` has `σ^{T_B} ⪰ 0`.

**Formalization Note.** The factor `1/M` is omitted (p.2, unnormalized states; a positive factor
does not affect positivity). `T_B` is the published `Information100.P04.gamma`; `ρ^{⊗N}` is
`Information100.P04.copies ρ N`. Only `ρ^{T_B} ⪰ 0` is assumed, not `ρ ⪰ 0` (a generalization);
`N = 0` is allowed (then `ρ^{⊗0}` is the 1 × 1 identity and the claim still holds). -/
theorem localOutput_ppt {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] (ρ : Matrix (I × J) (I × J) ℂ)
    (hT : (QAlgorithms.Papers.Independent.Information100.P04.gamma ρ).PosSemidef)
    (N : ℕ) {m : ℕ} (A : Fin m → Matrix K (Fin N → I) ℂ) (B : Fin m → Matrix L (Fin N → J) ℂ) :
    (QAlgorithms.Papers.Independent.Information100.P04.gamma
      (localOutput ρ N A B)).PosSemidef := by sorry

end BoundEntPPT

