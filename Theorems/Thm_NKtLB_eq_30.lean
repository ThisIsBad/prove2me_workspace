import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_IsReconstructivePRG
import Definitions.Def_NKtLB_alg1Out
import Definitions.Def_NKtLB_nKt
import Definitions.Def_NKtLB_NTIME
import Definitions.Def_NKtLB_coNTIME
import Definitions.Def_NKtLB_expBound
import Definitions.Def_NKtLB_RnKt
import Definitions.Def_NKtLB_toEReal

namespace NKtLB

/-- **Equation (30): the output of Algorithm 1 has small `nKt`** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Eqs. (29)–(30), p.76):
"`nKt(s_{i₀}) ≤ nK^{t₁}(s_{i₀}) + log t₁ ≤ K^{t₀,L^{≤5n}}(s_{i₀}) + n + 5εn + O(log³ n + log i₀)
≤ n + 5εn + O(log³ n + log i₀ + log log(1/(γ − 1/2)))` (by Equation (29))
`≤ n + 5εn + O(log³ n + log log(1/(γ − 1/2)))`, (30)".

In the setting of the proof of Theorem 8 (p.74; see `claim_108`), for all large enough `n`, if
Algorithm 1 run on `(γ, 1^n)` with oracle `L` outputs a string `s` (`s = s_{i₀}`), then
`nKt(s) ≤ n + 5εn + C · (log³ n + log log(1/(γ − 1/2)))`.

**Formalization Note.** The output of Algorithm 1 is `alg1Out` (the first `i₀ ≥ 2` with
`θ_{i₀} > n/(2 − 2γ′)`). The constant `C` of the `O(·)` depends on `U`, on the family `F` and on
`b` (fixed at the start of the proof, p.74; the seed lengths of Algorithm 1 are `O(b³ log³ n)`), and
comes before `γ`, `ε` and `L`; "large enough `n`" comes after `L`. -/
theorem eq_30 (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code)
    (c : ℕ) (F : PRGFamily) (hF : IsReconstructivePRG c F) :
    ∀ b : ℕ, ∃ C : ℝ, ∀ γ : ℝ, 1 / 2 < γ → γ < 1 → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ L : Set (List Bool), L ∈ NTIME (expBound ε) → L ∈ coNTIME (expBound ε) →
        L ⊆ RnKt U (fun k => γ * k) →
        (∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ^ n / (n : ℝ) ^ b ≤ (Set.ncard (L ∩ {x : List Bool | x.length = n}) : ℝ)) →
      ∀ᶠ n : ℕ in Filter.atTop, ∀ s : List Bool, alg1Out F L γ b n = some s →
        toEReal (nKt U ∅ ⊤ s [] []) ≤
          ((n + 5 * ε * n + C * ((Real.logb 2 n) ^ 3 +
            Real.logb 2 (Real.logb 2 (1 / (γ - 1 / 2)))) : ℝ) : EReal) := by sorry

end NKtLB

