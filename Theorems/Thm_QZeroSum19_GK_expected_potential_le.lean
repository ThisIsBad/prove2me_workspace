import Mathlib
import Definitions.Def_QZeroSum19_GK_Setting

open Matrix

namespace QZeroSum19.GK

/-- Proof of Lemma 1, p. 5, first display: after `t` iterations of Algorithm 1 with steps
`η(τ) ∈ [0, 1/2]`, `E[Φ(t)] ≤ nm · e^{3 Σ_{τ=1}^{t} η(τ)²}`. -/
theorem expected_potential_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) (η : ℕ → ℝ) (hη : ∀ τ, 1 ≤ τ → 0 ≤ η τ ∧ η τ ≤ 1 / 2) (t : ℕ) :
    expect A η t (fun ω => potential A (xAfter η ω t) (yAfter η ω t)) ≤
      (n : ℝ) * m * Real.exp (3 * ∑ τ ∈ Finset.Icc 1 t, η τ ^ 2) := by sorry

end QZeroSum19.GK

