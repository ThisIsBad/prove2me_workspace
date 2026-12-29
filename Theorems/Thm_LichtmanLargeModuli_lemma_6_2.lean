import Mathlib
import Definitions.Def_LichtmanLargeModuli

namespace LichtmanLargeModuli

theorem lemma_6_2 :
    ∀ a : ℤ, a ≠ 0 → ∀ δ ε : ℝ, 0 < δ → 0 < ε →
      ∃ E K x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (Q : ℝ) (A : Finset ℕ),
        Q ≤ x ^ (1 - ε) → (∀ n ∈ A, x ≤ n ∧ (n : ℝ) ≤ 2 * x) →
        ∑ q ∈ dyad Q,
            (if Int.gcd (q : ℤ) a = 1 then
              tauR q * |((A.filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)])).card : ℝ) -
                (1 / (q.totient : ℝ)) * ((A.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ)|
            else 0) ≤ K * x ^ δ * (A.card : ℝ) ^ (1 - δ) * Real.log x ^ E := by
  sorry

end LichtmanLargeModuli

