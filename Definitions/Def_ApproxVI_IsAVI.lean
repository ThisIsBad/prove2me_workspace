import Mathlib

namespace ApproxVI

/-- The approximate value iteration recursion (5) of Ramaswamy & Bhatnagar, *Analyzing
Approximate Value Iteration Algorithms*, arXiv:1709.04673v5, §3, p.6:
`J_{n+1} = J_n + a(n) [T J_n − J_n + ε_n + M_{n+1}]`, `n ≥ 0`, for one sample path:
`J n` is the iterate, `e n` the approximation error `ε_n`, `M (n+1)` the noise `M_{n+1}`.

**Formalization Note** `ℝ^d` is `Fin d → ℝ`. `T` is any map; the page's `T` is the Bellman
operator (3), and the statements add the contraction property (AV1). `M 0` does not occur. -/
def IsAVI {d : ℕ} (T : (Fin d → ℝ) → (Fin d → ℝ)) (a : ℕ → ℝ)
    (J e M : ℕ → Fin d → ℝ) : Prop :=
  ∀ n, J (n + 1) = J n + a n • (T (J n) - J n + e n + M (n + 1))

end ApproxVI
