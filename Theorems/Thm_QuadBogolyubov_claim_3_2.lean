import Mathlib
import Definitions.Def_QuadBogolyubov_HasRankAtLeast

set_option autoImplicit false

open scoped BigOperators Pointwise

namespace QuadBogolyubov

/-- **Claim 3.2 (Translates).** For every quadratic variety `W ⊆ 𝔽₂ⁿ` and every `x₀ ∈ 𝔽₂ⁿ`, the
translate `x₀ + W` is a quadratic variety with the same complexity `(d₁, d₂)` and the same rank.

Castro-Silva, Golovnev, Gur, Wolf, *A Quadratic Bogolyubov Theorem and Quantum Worst-Case to
Average-Case Reductions*, STOC 2027 submission (held manuscript, sha256 9d91dee3…), Claim 3.2, p.10: "If W ⊆ F₂ⁿ is a quadratic variety, then for all x0 ∈ F₂ⁿ the set x0 + W is
a quadratic variety with the same codimension and the same rank as W."

**Formalization Note.** "codimension" is the complexity `(d₁, d₂)` of the representation. "the same
rank" is `∀ r, rk(W') ≥ r ↔ rk(W) ≥ r` (`HasRankAtLeast`), which also covers `d₂ = 0` (infinite
rank). `x₀ + W` is the pointwise translate `x₀ +ᵥ W.carrier`. -/
theorem claim_3_2 {n : ℕ} (W : QuadVariety n) (x₀ : Fin n → ZMod 2) :
    ∃ W' : QuadVariety n, W'.carrier = x₀ +ᵥ W.carrier ∧ W'.d1 = W.d1 ∧ W'.d2 = W.d2 ∧
      ∀ r : ℝ, HasRankAtLeast W' r ↔ HasRankAtLeast W r := by sorry

end QuadBogolyubov

