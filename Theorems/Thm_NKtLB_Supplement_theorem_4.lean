import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_Supplement_SoIAt
import Definitions.Def_NKtLB_Supplement_rnKt
import Definitions.Def_NKtLB_nKt
import Definitions.Def_NKtLB_Supplement_FewEXP
import Definitions.Def_NKtLB_Supplement_NP
import Definitions.Def_NKtLB_Supplement_BPTIMEO
import Definitions.Def_NKtLB_Supplement_qpoly
import Definitions.Def_NKtLB_Supplement_BPEXPPar
import Definitions.Def_NKtLB_Supplement_EXPPar
import Definitions.Def_NKtLB_Supplement_NPpoly
import Definitions.Def_NKtLB_Supplement_coNPpoly

namespace NKtLB.Supplement

/-- **Theorem 4 (Strong Complexity Collapses from SoI)** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorem 4, p.9): "The following
results hold:
(i) [Uniform Collapses]
– If SoI holds for nKt or rnKt with error `e(n) = O(log n)`, then `FewEXP ⊆ BPP^{NP}`.
– If SoI holds for nKt or rnKt with error `e(n) = poly(log n)`, then `FewEXP ⊆ BPTIME^{NP}[n^{poly(log n)}]`.
(ii) [Nonuniform Collapses]
– If SoI holds for rnKt with error `e(n) = O(log n)`, then `BPEXP^{∥NP} ⊆ NP/poly ∩ coNP/poly`.
– If SoI holds for nKt with error `e(n) = O(log n)`, then `EXP^{∥NP} ⊆ NP/poly ∩ coNP/poly`."

**Formalization Note.** For every valid universal machine `U` (base readings R1, R2). "SoI holds
for `μ` with error `e(n) = O(log n)`" is `∃ c > 0, ∃ N, ∀ n ≥ N, SoIAt μ n (c·log₂ n)` and "with error
`e(n) = poly(log n)`" is `∃ c > 0, ∃ N, ∀ n ≥ N, SoIAt μ n ((log₂ n)^c)` (p.5 definition; an `O(·)`
bound constrains only large `n`). `nKt` is the base `nKt` with `O = ∅`, `rnKt = rnKt_{2/3}` (p.22). `BPP^{NP} = ⋃_k ⋃_{A ∈ NP} BPTIME^A[n^k]`,
`BPTIME^{NP}[n^{poly(log n)}] = ⋃_c ⋃_{A ∈ NP} BPTIME^A[n^{(log n)^c}]`, `EXP^{∥NP} = ⋃_{A ∈ NP} EXP^{∥A}`,
`BPEXP^{∥NP} = ⋃_{A ∈ NP} BPEXP^{∥A}`. -/
theorem theorem_4 (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code) :
    ((((∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → SoIAt (fun x y => nKt U ∅ ⊤ x y []) n (c * Real.logb 2 n)) ∨ (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → SoIAt (fun x y => rnKt U ∅ (2 / 3) x y) n (c * Real.logb 2 n))) →
      FewEXP ⊆ {L | ∃ k : ℕ, ∃ A ∈ NP, L ∈ BPTIMEO A (fun n => n ^ k)}) ∧
    (((∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → SoIAt (fun x y => nKt U ∅ ⊤ x y []) n (Real.logb 2 n ^ c)) ∨ (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → SoIAt (fun x y => rnKt U ∅ (2 / 3) x y) n (Real.logb 2 n ^ c))) →
      FewEXP ⊆ {L | ∃ c : ℕ, ∃ A ∈ NP, L ∈ BPTIMEO A (qpoly c)})) ∧
    ((∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → SoIAt (fun x y => rnKt U ∅ (2 / 3) x y) n (c * Real.logb 2 n)) →
      {L | ∃ A ∈ NP, L ∈ BPEXPPar A} ⊆ NPpoly ∩ coNPpoly) ∧
    ((∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → SoIAt (fun x y => nKt U ∅ ⊤ x y []) n (c * Real.logb 2 n)) →
      {L | ∃ A ∈ NP, L ∈ EXPPar A} ⊆ NPpoly ∩ coNPpoly) := by sorry

end NKtLB.Supplement

