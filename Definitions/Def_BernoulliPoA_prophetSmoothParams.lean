import Mathlib
import Definitions.Def_BernoulliPoA_binomExp

namespace BernoulliPoA

/-- **`(λ, μ, q)`-smoothness.** Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, §3.2, display (28), p.19: the pairs `(λ, μ)` with `λ ≥ 0`, `μ ∈ [0, 1)` such that
`(1/q) k c^q(1 + m) ≤ λ k c(k) + μ m c^q(m)` for all `k, m ∈ ℕ` and all `c ∈ C`. -/
def prophetSmoothParams (C : Set (ℕ → ℝ)) (q : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 < 1 ∧ ∀ c ∈ C, ∀ k m : ℕ,
    (1 / q) * k * binomExp c q (1 + m) ≤ x.1 * k * c k + x.2 * m * binomExp c q m}

end BernoulliPoA
