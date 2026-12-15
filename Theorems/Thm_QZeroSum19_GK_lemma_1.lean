import Mathlib
import Definitions.Def_QZeroSum19_GK_Setting

open Matrix

namespace QZeroSum19.GK

/-- **Lemma 1** (p. 3), fixed accuracy-goal version: for `δ ∈ (0, 1/3)` and `ε ∈ (0, 1)`,
running Algorithm 1 with `η = ε/4`, with probability at least `1 − δ` the normalized iterates
`x/‖x‖₁` and `y/‖y‖₁` are `ε`-optimal after `T = ⌈16 ln(nm/δ)/ε²⌉` iterations (stated at every
`t ≥ T`). -/
theorem lemma_1 {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) (δ ε : ℝ) (hδ : 0 < δ) (hδ3 : δ < 1 / 3) (hε : 0 < ε)
    (hε1 : ε < 1) (t : ℕ) (ht : ⌈16 * Real.log ((n : ℝ) * m / δ) / ε ^ 2⌉₊ ≤ t) :
    1 - δ ≤ prob A (etaFixed ε) t (fun ω =>
      IsEpsOptimalAlice A ε (normalize (xAfter (etaFixed ε) ω t)) ∧
      IsEpsOptimalBob A ε (normalize (yAfter (etaFixed ε) ω t))) := by sorry

end QZeroSum19.GK

