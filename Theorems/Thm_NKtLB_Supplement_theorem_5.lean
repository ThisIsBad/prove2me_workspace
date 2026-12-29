import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_Supplement_SoIAt
import Definitions.Def_NKtLB_Supplement_rnKt
import Definitions.Def_NKtLB_nKt
import Definitions.Def_NKtLB_Supplement_GapMrnKtP
import Definitions.Def_NKtLB_Supplement_PromiseIn
import Definitions.Def_NKtLB_Supplement_NPpoly
import Definitions.Def_NKtLB_Supplement_coNPpoly
import Definitions.Def_NKtLB_Supplement_MKtP
import Definitions.Def_NKtLB_NTIME
import Definitions.Def_NKtLB_coNTIME
import Definitions.Def_NKtLB_Supplement_qpoly

namespace NKtLB.Supplement

/-- **Theorem 5 (Refined Meta-Complexity Landscape Under SoI)** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorem 5, p.10): "The
following results hold:
(i) [Nonuniform Upper Bound] If SoI with error `e(n) = O(log n)` holds for rnKt, then
`Gap-MrnKtP[n − O(log n), n − 1] ∈ NP/poly ∩ coNP/poly`.
(ii) [Uniform Lower Bound] If SoI with error `e(n) = poly(log n)` holds for either nKt or rnKt, then
`MKtP ∉ NTIME[n^{poly(log n)}] ∩ coNTIME[n^{poly(log n)}]`."

**Formalization Note.** For every valid universal machine `U` (base readings R1, R2). "SoI holds
for `μ` with error `e(n) = O(log n)`" is `∃ c > 0, ∃ N, ∀ n ≥ N, SoIAt μ n (c·log₂ n)` and "with error
`e(n) = poly(log n)`" is `∃ c > 0, ∃ N, ∀ n ≥ N, SoIAt μ n ((log₂ n)^c)` (p.5 definition; an `O(·)`
bound constrains only large `n`). `nKt` is the base `nKt` with `O = ∅`, `rnKt = rnKt_{2/3}` (p.22). In (i), `n − O(log n)` is `n − d·log₂ n` for some `d > 0` (the proof, via Lemma 88, p.60,
gives one such `d`), and promise membership is `PromiseIn` (p.10). In (ii),
`NTIME[n^{poly(log n)}] = ⋃_c NTIME[n^{(log n)^c}]`, likewise for coNTIME. -/
theorem theorem_5 (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code) :
    ((∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → SoIAt (fun x y => rnKt U ∅ (2 / 3) x y) n (c * Real.logb 2 n)) →
      ∃ d : ℝ, 0 < d ∧ PromiseIn (GapMrnKtP U (fun n => n - d * Real.logb 2 n) (fun n => n - 1))
        (NPpoly ∩ coNPpoly)) ∧
    (((∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → SoIAt (fun x y => nKt U ∅ ⊤ x y []) n (Real.logb 2 n ^ c)) ∨ (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → SoIAt (fun x y => rnKt U ∅ (2 / 3) x y) n (Real.logb 2 n ^ c))) →
      MKtP U ∉ {L | ∃ c : ℕ, L ∈ NTIME (qpoly c)} ∩ {L | ∃ c : ℕ, L ∈ coNTIME (qpoly c)}) := by sorry

end NKtLB.Supplement

