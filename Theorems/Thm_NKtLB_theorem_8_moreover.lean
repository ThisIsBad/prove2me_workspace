import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_MnKtP
import Definitions.Def_NKtLB_RnKt
import Definitions.Def_NKtLB_Dense
import Definitions.Def_NKtLB_NTIME
import Definitions.Def_NKtLB_coNTIME
import Definitions.Def_NKtLB_expBound

namespace NKtLB

/-- **Theorem 8, "moreover" part** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorem 8, p.12): "Moreover, given a constant
`1/2 < γ < 1`, there exists `ε = ε(γ) > 0` such that, for every dense language `L ⊆ R_{nKt[γ·n]}`, we
have `L ∉ NTIME[2^{εn}] ∩ coNTIME[2^{εn}]`."

**Formalization Note.** For every valid universal machine `U` (readings R1, R2). `NTIME[2^{εn}]`
is `NTIME (expBound ε)`, time `O(2^{εn})` (reading R3). `ε` depends on `γ` (and `U`), not on `L`. -/
theorem theorem_8_moreover (U : Machine) (code : Machine → List Bool)
    (hU : IsValidUniversal U code) :
    ∀ γ : ℝ, 1 / 2 < γ → γ < 1 → ∃ ε : ℝ, 0 < ε ∧ ∀ L : Set (List Bool), Dense L →
      L ⊆ RnKt U (fun n => γ * n) → L ∉ NTIME (expBound ε) ∩ coNTIME (expBound ε) := by sorry

end NKtLB

