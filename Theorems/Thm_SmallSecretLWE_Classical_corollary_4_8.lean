import Mathlib
import Definitions.Def_PrefixMixLearn_Proper_Machine
import Definitions.Def_SmallSecretLWE_Classical_Basic
import Definitions.Def_SmallSecretLWE_Classical_Encoding

open PrefixMixLearn.Proper (Program HaltsWithin outProb)

namespace SmallSecretLWE.Classical

/-- Corollary 4.8 (both items). There is an absolute constant `C > 0` such that for every fixed
`α ∈ (0, 1)` there are one fair-coin log-cost program `P` (given `R, δ` through the parameter
oracle) and constants `K > 0`, `c` with the following property. For all positive integers
`k, n, l, q`, every `m`, all reals `R ≥ 0`, `δ ∈ (0, 1/2)` and every `A ∈ Z_q^{m×n}` with
exactly `k` nonzero entries per row, if the conditions of item 1
(`⌈k/2⌉ ≤ l ≤ n − ⌊k/2⌋`, `m ≥ (1/α) l ln(qn/(R/4+l)) (q−1)^{⌊k/2⌋} (Cn/l)^{⌈k/2⌉}`, and
`f = (q−1)^{⌊k/2⌋} (Cn/l)^{⌈k/2⌉} √(binom(n,l)(q−1)^l / binom(⌊R/4⌋+l, l))`) or of item 2
(`k ≤ l ≤ n`, `m ≥ (1/α) l ln(qn/(R/4+l)) (Cn/l)^k`, and
`f = (Cn/l)^k √(binom(n,l)(q−1)^l / binom(⌊R/4⌋+l, l))`) hold, then every run of `P` on `A`
halts within log-cost `K f (ln(2 + f + q + n + m + 1/δ))^c`, and with probability at least
`1 − 2δ` it outputs `c ∈ Z_q^m` with
`‖c‖_1 ≤ (4/ln(1/α))(l ln(qn/(R/4+l)) + ln(1/δ) + ln ln(1/δ) + 12)`, `c_i ∈ {±1}` for some
`i`, and `‖A^T c‖_1 ≤ R`. -/
theorem corollary_4_8 :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α < 1 →
    ∃ (P : Program) (K : ℝ) (c : ℕ), 0 < K ∧
      ∀ (k n l q m : ℕ) [NeZero q], 0 < k → 0 < n → 0 < l →
      ∀ (R δ : ℝ), 0 ≤ R → 0 < δ → δ < 1 / 2 →
      ∀ A : Matrix (Fin m) (Fin n) (ZMod q), HasKSparseRows k A →
      ∀ f : ℝ,
        (((k + 1) / 2 ≤ l ∧ l + k / 2 ≤ n ∧
            1 / α * ((l : ℝ) * Real.log ((q : ℝ) * n / (R / 4 + l))) *
              ((q : ℝ) - 1) ^ (k / 2) * (C * n / l) ^ ((k + 1) / 2) ≤ (m : ℝ) ∧
            f = ((q : ℝ) - 1) ^ (k / 2) * (C * n / l) ^ ((k + 1) / 2) *
              Real.sqrt ((n.choose l : ℝ) * ((q : ℝ) - 1) ^ l /
                ((⌊R / 4⌋₊ + l).choose l : ℝ))) ∨
         (k ≤ l ∧ l ≤ n ∧
            1 / α * ((l : ℝ) * Real.log ((q : ℝ) * n / (R / 4 + l))) * (C * n / l) ^ k ≤
              (m : ℝ) ∧
            f = (C * n / l) ^ k *
              Real.sqrt ((n.choose l : ℝ) * ((q : ℝ) - 1) ^ l /
                ((⌊R / 4⌋₊ + l).choose l : ℝ)))) →
        HaltsWithin P (paramOracle [R, δ]) (matrixInput k l A)
            (K * f * Real.log (2 + f + q + n + m + 1 / δ) ^ c) ∧
          1 - 2 * δ ≤ outProb P (paramOracle [R, δ]) (matrixInput k l A) (fun o =>
            ∃ cv : Fin m → ZMod q, o = vecCells cv ∧
              l1 cv ≤ 4 / Real.log (1 / α) *
                ((l : ℝ) * Real.log ((q : ℝ) * n / (R / 4 + l)) + Real.log (1 / δ) +
                  Real.log (Real.log (1 / δ)) + 12) ∧
              (∃ i, cv i = 1 ∨ cv i = -1) ∧
              l1 (A.transpose.mulVec cv) ≤ R) := by sorry

end SmallSecretLWE.Classical

