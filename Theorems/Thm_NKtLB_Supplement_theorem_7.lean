import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_Supplement_MKtP
import Definitions.Def_NKtLB_NTIME
import Definitions.Def_NKtLB_coNTIME
import Definitions.Def_NKtLB_Supplement_qpoly
import Definitions.Def_NKtLB_Supplement_GapMrnKtP
import Definitions.Def_NKtLB_Supplement_NP
import Definitions.Def_NKtLB_Supplement_PrBPTIMEPar

namespace NKtLB.Supplement

/-- **Theorem 7 (A Quick Lower Bound Consequence)** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorem 7, p.11): "The following result
holds: `MKtP ∉ NTIME[n^{poly(log n)}] ∩ coNTIME[n^{poly(log n)}]` or `Gap-MrnKtP[s₁, s₂] ∉
pr-BPTIME[n^{poly(log n)}]^{∥NP}`, where `s₁(n) = n − poly(log n)` and `s₂(n) = n − 1`."

**Formalization Note.** For every valid universal machine `U`. The classes `C[n^{poly(log n)}]` are
`⋃_c C[n^{(log n)^c}]`; `pr-BPTIME[T]^{∥NP} = ⋃_{A ∈ NP} pr-BPTIME[T]^{∥A}` (non-adaptive queries). The
second disjunct is read for every exponent `c₁`: `s₁(n) = n − (log₂ n)^{c₁}` for every `c₁ ∈ ℕ` (the
reading the proof supports; it is the strongest reading, since a larger `c₁` gives an easier
problem). -/
theorem theorem_7 (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code) :
    MKtP U ∉ {L | ∃ c : ℕ, L ∈ NTIME (qpoly c)} ∩ {L | ∃ c : ℕ, L ∈ coNTIME (qpoly c)} ∨
    ∀ c₁ : ℕ, GapMrnKtP U (fun n => n - Real.logb 2 n ^ c₁) (fun n => n - 1) ∉
      {P | ∃ c₂ : ℕ, ∃ A ∈ NP, P ∈ PrBPTIMEPar A (qpoly c₂)} := by sorry

end NKtLB.Supplement

