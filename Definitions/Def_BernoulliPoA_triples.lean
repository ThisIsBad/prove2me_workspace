import Mathlib

namespace BernoulliPoA

/-- **The index set `T`.** Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, §3.2, display (30), p.19: `T = {(c, k, m) : c ∈ C \ {c₀}, k ∈ ℕ₊, m ∈ ℕ}`.

**Formalization Note** "`c ≠ c₀`" is read as "`c` is nonzero at some load `≥ 1`", because `c 0` is free in `IsCostClass`. A triple is
`(c, k, m)` as an element of `(ℕ → ℝ) × ℕ × ℕ`. -/
def triples (C : Set (ℕ → ℝ)) : Set ((ℕ → ℝ) × ℕ × ℕ) :=
  {t | t.1 ∈ C ∧ (∃ j, 1 ≤ j ∧ t.1 j ≠ 0) ∧ 1 ≤ t.2.1}

end BernoulliPoA
