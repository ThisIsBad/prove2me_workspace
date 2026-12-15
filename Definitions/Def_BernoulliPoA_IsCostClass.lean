import Mathlib

namespace BernoulliPoA

/-- **Family of cost functions.** Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, §2.1, p.10 (`c_e : ℕ → [0,∞)` nondecreasing) and Definition 2, p.17
("a family `C` of nonnegative and nondecreasing costs"): every `c ∈ C` is nonnegative and nondecreasing on the loads `k ≥ 1`.

**Formalization Note** The value `c 0` is unconstrained: no cost in this mission is ever read at load `0`. A resource in
a played strategy has load at least `1`, `binomExp` reads `c (1 + j)` only, and `k * c k` vanishes at `k = 0`. -/
def IsCostClass (C : Set (ℕ → ℝ)) : Prop :=
  ∀ c ∈ C, (∀ k, 1 ≤ k → 0 ≤ c k) ∧ ∀ k l, 1 ≤ k → k ≤ l → c k ≤ c l

end BernoulliPoA
