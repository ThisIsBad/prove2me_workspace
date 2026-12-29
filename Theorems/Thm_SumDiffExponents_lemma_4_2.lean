import Mathlib

namespace SumDiffExponents

/-- **Lemma 4.2** (Tomar, *Certified upper bounds for two sum-difference exponents*, hexagon:2611.00469v1, p. 10; (G1)–(G3) on p. 8). Let `L ∈ ℝ` and `h : {0, …, 12}² → ℝ` satisfy (G1)–(G3) whenever
all indices involved are at most `12`. Then the displayed linear inequality holds.

**Formalization Note.** `h` is a function on `ℕ × ℕ`, and every hypothesis bounds its indices by `12`, so values of
`h` outside `{0, …, 12}²` play no role. Each of (G1) and (G2) is split into its separate inequalities. -/
theorem lemma_4_2 (L : ℝ) (h : ℕ → ℕ → ℝ)
    (hG1x : ∀ i j, i + 2 ≤ 12 → j ≤ 12 → h (i + 2) j + h i j ≤ 2 * h (i + 1) j)
    (hG1y : ∀ i j, i ≤ 12 → j + 2 ≤ 12 → h i (j + 2) + h i j ≤ 2 * h i (j + 1))
    (hG2x : ∀ i j, i + 1 ≤ 12 → j ≤ 12 → h i j ≤ h (i + 1) j)
    (hG2y : ∀ i j, i ≤ 12 → j + 1 ≤ 12 → h i j ≤ h i (j + 1))
    (hG2nonneg : ∀ i j, i ≤ 12 → j ≤ 12 → 0 ≤ h i j)
    (hG3 : ∀ i j, i + 1 ≤ 12 → j + 1 ≤ 12 → L + h i j ≤ h (i + 1) j + h i (j + 1)) :
    628732719440 * L + 115396751750 * h 0 1 + 500183187638 * h 0 3 + 248591603812 * h 0 4
        + 900281603795 * h 1 2 + 967541424815 * h 2 1 + 386723275812 * h 3 0 + 73889341268 * h 3 1
        + 156315592518 * h 4 0
      ≤ 115396751750 * h 0 2 + 115396751750 * h 1 1 + 11215940128 * h 1 3
        + 3735646057220 * h 2 2 := by sorry

end SumDiffExponents

