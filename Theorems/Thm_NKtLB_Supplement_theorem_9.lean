import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_Supplement_GapMrnKtP
import Definitions.Def_NKtLB_Supplement_RrnKt
import Definitions.Def_NKtLB_Dense
import Definitions.Def_NKtLB_Supplement_PromiseIn
import Definitions.Def_NKtLB_Supplement_AMTIME
import Definitions.Def_NKtLB_Supplement_coAMTIME
import Definitions.Def_NKtLB_Supplement_AM
import Definitions.Def_NKtLB_Supplement_coAM
import Definitions.Def_NKtLB_Supplement_SIZEO
import Definitions.Def_NKtLB_Supplement_qpoly
import Definitions.Def_NKtLB_expBound

namespace NKtLB.Supplement

/-- **Theorem 9 (Complexity Lower Bounds for Estimating rnKt)** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorem 9, pp.12–13): "The
following statements hold:
1. For every constant `1/2 < γ < 1`, there exists a constant `ε > 0` such that
`Gap-MrnKtP[γ · n, n − 1] ∉ AMTIME[2^{εn}] ∩ coAMTIME[2^{εn}]`. Moreover, given a constant
`1/2 < γ < 1`, there exists `ε(γ) > 0` such that, for every dense language `L ⊆ R_{rnKt}[γ·n]`, we have
`L ∉ AMTIME[2^{εn}] ∩ coAMTIME[2^{εn}]`.
2. For every constant `γ > 0`, `Gap-MrnKtP[2^{log^γ n}, n − 1] ∉ AMTIME[n^{polylog(n)}]`. Moreover, for
every dense language `L ⊆ R_{rnKt}[2^{log^γ n}]`, we have `L ∉ coAMTIME[n^{polylog(n)}]`.
3. For every constant `γ > 0` and `O ∈ AM ∩ coAM`, `Gap-MrnKtP[2^{log^γ n}, n − 1] ∉
SIZE^O[n^{polylog(n)}]`. Moreover, for every dense language `L ⊆ R_{rnKt}[2^{log^γ n}]`, we have
`L ∉ SIZE^O[n^{polylog(n)}]`."

**Formalization Note.** For every valid universal machine `U`. A promise problem `∉ C` is
`¬ PromiseIn` (p.12); `2^{εn}` is the base `expBound ε`; `C[n^{polylog(n)}] = ⋃_c C[n^{(log n)^c}]`;
`log^γ n = (log₂ n)^γ`; dense is the base `Dense` (p.12). In items 2 and 3 the "moreover" part is
under the same `γ` (and `O`). -/
theorem theorem_9 (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code) :
    ((∀ γ : ℝ, 1 / 2 < γ → γ < 1 → ∃ ε : ℝ, 0 < ε ∧
        ¬ PromiseIn (GapMrnKtP U (fun n => γ * n) (fun n => n - 1))
          (AMTIME (expBound ε) ∩ coAMTIME (expBound ε))) ∧
      (∀ γ : ℝ, 1 / 2 < γ → γ < 1 → ∃ ε : ℝ, 0 < ε ∧ ∀ L : Set (List Bool), Dense L →
        L ⊆ RrnKt U (fun n => γ * n) → L ∉ AMTIME (expBound ε) ∩ coAMTIME (expBound ε))) ∧
    (∀ γ : ℝ, 0 < γ →
      ¬ PromiseIn (GapMrnKtP U (fun n => (2 : ℝ) ^ (Real.logb 2 n ^ γ)) (fun n => n - 1))
          {L | ∃ c : ℕ, L ∈ AMTIME (qpoly c)} ∧
      ∀ L : Set (List Bool), Dense L → L ⊆ RrnKt U (fun n => (2 : ℝ) ^ (Real.logb 2 n ^ γ)) →
        L ∉ {L' | ∃ c : ℕ, L' ∈ coAMTIME (qpoly c)}) ∧
    (∀ γ : ℝ, 0 < γ → ∀ O : Set (List Bool), O ∈ AM ∩ coAM →
      ¬ PromiseIn (GapMrnKtP U (fun n => (2 : ℝ) ^ (Real.logb 2 n ^ γ)) (fun n => n - 1))
          {L | ∃ c : ℕ, L ∈ SIZEO O (qpoly c)} ∧
      ∀ L : Set (List Bool), Dense L → L ⊆ RrnKt U (fun n => (2 : ℝ) ^ (Real.logb 2 n ^ γ)) →
        L ∉ {L' | ∃ c : ℕ, L' ∈ SIZEO O (qpoly c)}) := by sorry

end NKtLB.Supplement

