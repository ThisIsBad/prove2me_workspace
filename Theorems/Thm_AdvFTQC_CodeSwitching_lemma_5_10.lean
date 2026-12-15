import Mathlib
import Definitions.Def_AdvFTQC_CodeSwitching_DualEncoding

open scoped BigOperators Matrix

namespace AdvFTQC.CodeSwitching

/-- **Lemma 5.10** (arXiv:2608.16857v2, p. 55).
1. Let `C` be a CSS subsystem code with CSS encoding map `Enc`. Then there is an encoding map
   `Enc^⊥` for the dualization `C^⊥ = (C_Z, C_X)` that is dual to `Enc` (Equation (33)), and it is
   unique: any two encoding maps of `C^⊥` dual to `Enc` are equal.
2. If `C = ⊗_{i ∈ [u]} C^i` is the subsystem product of CSS non-subsystem codes `C^i` with CSS
   encoding maps `Enc_i`, and `Enc` is a product encoding map (Definitions 3.8, 3.11), then
   `C^⊥ = ⊗_i C^{i⊥}` is the subsystem product of the dualized codes `C^{i⊥}` with their dual
   encoding maps `Enc_i^⊥`, and `Enc^⊥` is a product encoding map; that is, for all dual encoding
   maps `Enc_i^⊥` of the `Enc_i` and `Enc^⊥` of `Enc`, `Enc^⊥` is a product encoding map of
   `⊗_i C^{i⊥}` with respect to the `Enc_i^⊥` (which includes that each `C^{i⊥}` is a CSS
   non-subsystem code with CSS encoding map `Enc_i^⊥`, and `C^⊥ = ⊗_i C^{i⊥}`). -/
theorem lemma_5_10 {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    (∀ {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] [Fintype K']
        [DecidableEq K'] (D : EncodedCode F V K K'), D.IsCSSEncoding →
        (∃ D' : EncodedCode F V K K', IsDualEncoding D D') ∧
        ∀ D' D'' : EncodedCode F V K K', IsDualEncoding D D' → IsDualEncoding D D'' →
          D'.Same D'') ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {W Kᵢ : ι → Type} [∀ i, Fintype (W i)]
        [∀ i, DecidableEq (W i)] [∀ i, Fintype (Kᵢ i)] [∀ i, DecidableEq (Kᵢ i)]
        {K' : Type} [Fintype K'] [DecidableEq K']
        (Ci : ∀ i, EncodedCode F (W i) (Kᵢ i) Empty) (D : EncodedCode F (∀ i, W i) (∀ i, Kᵢ i) K'),
        IsProductEncoding Ci D →
        ∀ (Cip : ∀ i, EncodedCode F (W i) (Kᵢ i) Empty) (Dp : EncodedCode F (∀ i, W i) (∀ i, Kᵢ i) K'),
          (∀ i, IsDualEncoding (Ci i) (Cip i)) → IsDualEncoding D Dp → IsProductEncoding Cip Dp) := by sorry

end AdvFTQC.CodeSwitching

