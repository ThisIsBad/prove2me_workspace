import Mathlib
import Definitions.Def_UncrowdedColoring_paramState

namespace UncrowdedColoring

/-- **Lemma 4.1, (S1)–(S6)**, p.17.

Dhawan, Methuku, Vo, *List Coloring Uncrowded Hypergraphs at the Shattering Threshold*, STOC 2027
submission (manuscript sha256 2e7243ce…), Lemma 4.1, p.17, with the parameters (13)–(17), p.16.

**Formalization Note.** `k ≥ 2` and `0 < ε < 1` are the standing assumptions of §4 (p.16), and `d` is
real with `d ≥ d₀(k, ε)`. The Ω in (S2) is unfolded with the constant `c` before `d₀`:
`1 − keep_i ≥ c (log d)^{−k}` (p.14: implicit constants depend only on the fixed parameters `k`, `ε`).
`q_i ≫ d^{η/(k−1)}` in (S6) is uniform in `i`: for every `K` there is `d_K` with
`q_i ≥ K d^{η/(k−1)}` for all `d ≥ d_K` and all `i ∈ [s]`. -/
theorem lemma_4_1 (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
    (∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d : ℝ, (d₀ : ℝ) ≤ d →
      (∀ i : ℕ, 1 ≤ i → i + 1 ≤ numSteps ε d →
        -- (S1)
        (gammaSeq k ε d 1 = 0 ∧ 1 ≤ gammaSeq k ε d (i + 1) ∧
          gammaSeq k ε d (i + 1) ≤ Real.log d / (eta ε * (1 - eta ε))) ∧
        -- (S2)
        (1 - eta ε ≤ keep k ε d i ∧ c * Real.log d ^ (-(k : ℤ)) ≤ 1 - keep k ε d i) ∧
        -- (S3)
        (1 - alpha ε d ≤ uncolor k ε d i ∧
          uncolor k ε d i ≤ 1 - alpha ε d * (1 - eta ε))) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ numSteps ε d →
        -- (S4)
        (Real.log d ^ (-2 : ℤ) ≤ betaSeq k ε d i ∧
          betaSeq k ε d i ≤ (1 - alpha ε d * (1 - eta ε)) ^ (i - 1)) ∧
        -- (S5)
        (Real.log d / ((1 + ε) ^ (k - 1) * ((k : ℝ) - 1)) ≤
            tSeq k ε d i / qSeq k ε d i ^ (k - 1) ∧
          tSeq k ε d i / qSeq k ε d i ^ (k - 1) ≤
            Real.log d / ((1 + 5 * eta ε) ^ (k - 1) * ((k : ℝ) - 1))))) ∧
    -- (S6)
    ∀ K : ℝ, ∃ d₀ : ℕ, ∀ d : ℝ, (d₀ : ℝ) ≤ d → ∀ i : ℕ, 1 ≤ i → i ≤ numSteps ε d →
      K * d ^ (eta ε / ((k : ℝ) - 1)) ≤ qSeq k ε d i := by sorry

end UncrowdedColoring

