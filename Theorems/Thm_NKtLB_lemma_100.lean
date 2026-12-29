import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_rK
import Definitions.Def_NKtLB_toEReal

namespace NKtLB

/-- **Lemma 100 (randomness-efficient success amplification for `rK`)** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Lemma 100, p.67):
"For any oracle `O`, any time bound `t ∈ ℕ`, any length `n, m, r, l ∈ ℕ`, any real number
`δ ∈ (0, 1]`, and any strings `x ∈ {0,1}^n`, `y ∈ {0,1}^m` satisfying `n < t`, we have
`rK^{(poly(t/δ);2r),O^{≤l}}_{2/3}(x | y) ≤ rK^{(t;r),O^{≤l}}_δ(x | y) + O(log n/δ)`."

**Formalization Note.** `poly(t/δ)` is `⌈c·(t/δ)^c⌉ + c` and `O(log n/δ)` is `c·log₂(n/δ) + c`, one
`c` (depending only on `U`) before all data. `0 < n` excludes `n = 0`, where `log(n/δ)` is
undefined. Comparison in `EReal` with `rK = ∞` allowed on either side. -/
theorem lemma_100 (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code) :
    ∃ c : ℕ, ∀ (O : Set (List Bool)) (t n m r l : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ x y : List Bool, x.length = n → y.length = m → n < t → 0 < n →
        toEReal (rK U O l (⌈(c : ℝ) * ((t : ℝ) / δ) ^ c⌉₊ + c) (2 * r) (2 / 3) x y) ≤
          toEReal (rK U O l t r δ x y) + ((c * Real.logb 2 ((n : ℝ) / δ) + c : ℝ) : EReal) := by sorry

end NKtLB

