import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_rK
import Definitions.Def_NKtLB_nKt
import Definitions.Def_NKtLB_NTIME
import Definitions.Def_NKtLB_coNTIME
import Definitions.Def_NKtLB_expBound
import Definitions.Def_NKtLB_RnKt

namespace NKtLB

/-- **Lemma 105 (derandomizing `rK^L`)** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Lemma 105, p.72): "There exists some constant `C`
such that the following holds. If there exists `ε, γ ∈ (0, 1)` such that a language `L` satisfies
the following three properties: 1. `L ∈ NTIME[2^{εn}] ∩ coNTIME[2^{εn}]`, 2. `∀x ∈ L, nKt(x) ≥ γ·|x|`,
3. `∀n ∈ ℕ, L ∩ {0,1}^n ≠ ∅`, then for all large enough `n, m ∈ ℕ`, any `l, t, r ∈ ℕ` and any strings
`x ∈ {0,1}^n`, `y ∈ {0,1}^m`, we have
`nKt(x | y) ≤ rK^{(t;r),L^{≤l}}(x | y) + C · (ε · (n + m + l + r + 1/γ)/γ + log³(nmlr/γ) + log t)`."

**Formalization Note.** `C` depends only on `U` and comes before `ε, γ, L`; the threshold `N₀`
comes after `L`. `1 ≤ l` and `1 ≤ r` exclude `l = 0` and `r = 0`, where `log³(nmlr/γ)` is
undefined (`log 0`). Comparison in `EReal`; `rK = ∞` makes the bound trivial. -/
theorem lemma_105 (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code) :
    ∃ C : ℝ, ∀ ε γ : ℝ, 0 < ε → ε < 1 → 0 < γ → γ < 1 →
      ∀ L : Set (List Bool), L ∈ NTIME (expBound ε) → L ∈ coNTIME (expBound ε) →
        L ⊆ RnKt U (fun k => γ * k) →
        (∀ n : ℕ, ∃ x ∈ L, x.length = n) →
      ∃ N₀ : ℕ, ∀ n m : ℕ, N₀ ≤ n → N₀ ≤ m → ∀ l t r : ℕ, 1 ≤ l → 1 ≤ r →
        ∀ x y : List Bool, x.length = n → y.length = m →
          toEReal (nKt U ∅ ⊤ x y []) ≤ toEReal (rK U L l t r (2 / 3) x y) +
            ((C * (ε * (n + m + l + r + 1 / γ) / γ +
              (Real.logb 2 ((n : ℝ) * m * l * r / γ)) ^ 3 + Real.logb 2 t) : ℝ) : EReal) := by sorry

end NKtLB

