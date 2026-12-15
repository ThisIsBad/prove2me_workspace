import Mathlib
import Definitions.Def_AdvFTQC_CodeSwitching_LogicalOps

open scoped BigOperators Matrix

namespace AdvFTQC.CodeSwitching

/-- **Lemma 5.17** (multiplicativity passes to subsystem products; arXiv:2608.16857v2, p. 60).
For `i ∈ [3]` and `j ∈ [u]` let `C^{i,j}` be an `[[n_j, k_j]]_q` CSS non-subsystem code with CSS
encoding map `Enc^{i,j} : F_q^{k_j} → C^{i,j}_Z / C^{i,j⊥}_X`. For `i ∈ [3]` let
`C^i = ⊗_{j ∈ [u]} C^{i,j}` be the `[[|N|, |K|]]_q` subsystem product code with product encoding
map `Enc^i : F_q^K ⊕ F_q^{K'_i} → (C^i_Z + C^{i⊥}_X)/(C^i_Z ∩ C^{i⊥}_X)`, where
`N = ∏_j [n_j]`, `K = ∏_j [k_j]`. Assume that for every `j ∈ [u]` and all `x₁, x₂ ∈ F_q^{k_j}`,
`Enc^{1,j}(x₁) ∗ Enc^{2,j}(x₂) ⊆ Enc^{3,j}(x₁ ∗ x₂)` (37). Then for all `x₁, x₂ ∈ F_q^K`,
`Enc^1(x₁, 0) ∗ Enc^2(x₂, 0) ⊆ Enc^3(x₁ ∗ x₂, 0)`. -/
theorem lemma_5_17 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (u : ℕ) (n k : Fin u → ℕ)
    (C : ∀ (_ : Fin 3) (j : Fin u), EncodedCode F (Fin (n j)) (Fin (k j)) Empty)
    {K' : Fin 3 → Type} [∀ i, Fintype (K' i)] [∀ i, DecidableEq (K' i)]
    (Cprod : ∀ i, EncodedCode F (∀ j, Fin (n j)) (∀ j, Fin (k j)) (K' i))
    (hprod : ∀ i, IsProductEncoding (C i) (Cprod i))
    (h37 : ∀ j, IsMultiplicativeTriple (C 0 j) (C 1 j) (C 2 j)) :
    IsMultiplicativeTriple (Cprod 0) (Cprod 1) (Cprod 2) := by sorry

end AdvFTQC.CodeSwitching

