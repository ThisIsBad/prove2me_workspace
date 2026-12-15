import Mathlib
import Definitions.Def_QZeroSum19_GK_Setting

open Matrix

namespace QZeroSum19.GK

/-- **Lemma 1** (p. 3), anytime version, probability corrected from the printed "at least δ" to
`1 − δ`: for `δ ∈ (0, 1/3)`, with steps `η(τ) = 1/(2√τ)`, with probability at least `1 − δ`
the normalized iterates after every `s ≥ 1` iterations are `ε′(s)`-optimal, where
`ε′(s) = (2/√s)(3 ln s + ln(nm) + ln(1/δ) + 2)`. Stated for the first `t₀` iterations, for
every horizon `t₀`. -/
theorem lemma_1_anytime {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) (δ : ℝ) (hδ : 0 < δ) (hδ3 : δ < 1 / 3) (t₀ : ℕ) :
    1 - δ ≤ prob A etaAnytime t₀ (fun ω => ∀ s : ℕ, 1 ≤ s → s ≤ t₀ →
      IsEpsOptimalAlice A (epsAnytime n m δ s) (normalize (xAfter etaAnytime ω s)) ∧
      IsEpsOptimalBob A (epsAnytime n m δ s) (normalize (yAfter etaAnytime ω s))) := by sorry

end QZeroSum19.GK

