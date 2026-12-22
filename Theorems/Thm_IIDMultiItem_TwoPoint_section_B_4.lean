import Mathlib
import Definitions.Def_IIDMultiItem_TwoPoint_Counts

open scoped BigOperators

namespace IIDMultiItem.TwoPoint

/-- §B.4, (B.2)–(B.3). With `ϖ_{c,r} = Pr[|L| = c, e* = r]`,
`(3.6) = m b (1 − p^n) + ∑_{c=1}^m ∑_{r=0}^{m−c} c ϖ_{c,r} [ϕ_{c,r}]_+` (B.2), and, with
`π_0 = p^n`, `π_1 = q p^{n−1}`, `π_2 = 1 − p^n − n q p^{n−1}`, `E_r(w) = ∑_{k=0}^r (π_1 w)^k/k!`,
`E_{−1} = 0`, `G(w) = ∑_{c_2=0}^m (π_2 w)^{c_2}/c_2!`:
`ϖ_{c,r} = (m! π_0^c / c!) [w^{m−c}] G(w)(E_r(w)^n − E_{r−1}(w)^n)` (B.3). -/
theorem section_B_4 (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (a b p : ℝ) (ha : 0 < a) (hab : a < b)
    (hp0 : 0 < p) (hp1 : p < 1) :
    revFormula a b p n m =
      m * b * (1 - p ^ n) +
        ∑ c ∈ Finset.Icc 1 m, ∑ r ∈ Finset.range (m - c + 1),
          (c : ℝ) * lowMaxProb p n m c r * max (phi a b p c r) 0 ∧
    ∀ c r : ℕ, c ≤ m →
      lowMaxProb p n m c r =
        ((m.factorial : ℝ) * (p ^ n) ^ c / (c.factorial : ℝ)) *
          (expTrunc (1 - p ^ n - n * (1 - p) * p ^ (n - 1)) (m + 1) *
            (expTrunc ((1 - p) * p ^ (n - 1)) (r + 1) ^ n -
              expTrunc ((1 - p) * p ^ (n - 1)) r ^ n)).coeff (m - c) := by sorry

end IIDMultiItem.TwoPoint

