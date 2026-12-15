import Mathlib
import Definitions.Def_QZeroSum19_GK_Setting

open Matrix

namespace QZeroSum19.GK

/-- Proof of Lemma 1, p. 5, (3): for `δ' > 0` and `t ≥ 1` iterations with steps `η(τ) ∈ (0, 1/2]`,
with probability at least `1 − δ'`, every gap of the normalized iterates satisfies
`(Aȳ)_i − (Aᵀx̄)_j ≤ (ln(nm/δ') + 3 Σ_{τ=1}^{t} η(τ)²) / Σ_{τ=1}^{t} η(τ)`. -/
theorem eq_3 {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) (η : ℕ → ℝ) (hη : ∀ τ, 1 ≤ τ → 0 < η τ ∧ η τ ≤ 1 / 2)
    (δ' : ℝ) (hδ' : 0 < δ') (t : ℕ) (ht : 1 ≤ t) :
    1 - δ' ≤ prob A η t (fun ω => ∀ i j,
      (A *ᵥ normalize (yAfter η ω t)) i - (Aᵀ *ᵥ normalize (xAfter η ω t)) j ≤
        (Real.log ((n : ℝ) * m / δ') + 3 * ∑ τ ∈ Finset.Icc 1 t, η τ ^ 2) /
          ∑ τ ∈ Finset.Icc 1 t, η τ) := by sorry

end QZeroSum19.GK

