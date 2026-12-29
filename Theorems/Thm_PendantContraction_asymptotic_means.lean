import Mathlib
import Definitions.Def_PendantContraction_SubtreeOrder
import Definitions.Def_PendantContraction_Construction

set_option autoImplicit false

namespace PendantContraction

/-- **Asymptotic mean orders** (Alexander M. Kramer, *Contracting a pendant edge can increase the mean
subtree order*, hexagon:2611.00151v2, Section 2, p. 2). `μ(H_t) = (107/15) t + O(1)` and
`μ(G_t) = (64/9) t + O(1)`. Their difference is `−t/45 + O(1) = −n/450 + O(1)`, where `n = 10t + 1` is the order
of `G_t`.

**Formalization Note.** `f(t) = g(t) + O(1)` is written as one constant `C`, chosen before `t`, with
`|f(t) − g(t)| ≤ C` for every `t ≥ 1`. This is equivalent to the bound for all large `t`, because finitely many
values of `t` only enlarge `C`. The difference is `μ(G_t) − μ(H_t)`. -/
theorem asymptotic_means :
    (∃ C : ℚ, ∀ t : ℕ+, |meanOrder (H t) - 107 / 15 * (t : ℚ)| ≤ C) ∧
    (∃ C : ℚ, ∀ t : ℕ+, |meanOrder (G t) - 64 / 9 * (t : ℚ)| ≤ C) ∧
    (∃ C : ℚ, ∀ t : ℕ+, |meanOrder (G t) - meanOrder (H t) - (-((t : ℚ) / 45))| ≤ C) ∧
    (∃ C : ℚ, ∀ t : ℕ+,
      |meanOrder (G t) - meanOrder (H t) - (-((Nat.card (GVertex t) : ℚ) / 450))| ≤ C) := by sorry

end PendantContraction

