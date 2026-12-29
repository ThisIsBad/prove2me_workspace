import Mathlib
import Definitions.Def_EuclidUniform_Derivation
import Definitions.Def_EuclidUniform_EuclideanStructures

namespace EuclidUniform

/-- **Proposition 7** (Davies, *The Euclidean algorithm is not optimal among uniform processes*,
hexagon:2610.00604v1, Proposition 7, p. 7). For coprime `a, b ≥ 1`,
`calls_rem(N_ε, ⊥⊥, a, b) = G(a, b)`. For `(a, b) ≠ (0, 0)`,
`G(a, b) ≤ calls_rem(N₀, gcd, a, b) ≤ G(a, b) + 2`, and the same bounds hold for
`calls_rem(N_ε, gcd, a, b)`.

**Formalization Note.** `callsRem` is the minimum over certificates (finite generated partial
substructures all of whose homomorphisms preserve the answer) and is defined independently of
derivations. It takes values in `ℕ∞`, so the upper bounds assert that certificates exist. -/
theorem proposition_7 :
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      callsRem Neps coprimeRel a b = (G a b : ℕ∞)) ∧
    (∀ a b : ℕ, (a, b) ≠ (0, 0) →
      ((G a b : ℕ∞) ≤ callsRem N0 gcdFn a b ∧ callsRem N0 gcdFn a b ≤ (G a b : ℕ∞) + 2) ∧
      ((G a b : ℕ∞) ≤ callsRem Neps gcdFn a b ∧
        callsRem Neps gcdFn a b ≤ (G a b : ℕ∞) + 2)) := by sorry

end EuclidUniform

