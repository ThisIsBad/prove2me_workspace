import Mathlib

namespace BernoulliPoA

/-- **Binomial expectation** `c^q`. Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, §2.2, display (18), p.14: `c^q(k) = q E[c(1 + X)]` with
`X ∼ Binomial(k - 1, q)`, written out as `q ∑_{j=0}^{k-1} C(k-1, j) q^j (1-q)^{k-1-j} c(1 + j)`.

**Formalization Note** The subtractions are in `ℕ` and correct for `j < k`. At `k = 0`, where (18) has no meaning, the range is
empty and `c^q(0) = 0`; the paper only reads this value multiplied by `m = 0` (in (28), (EC.1)). `c 0` is never read. -/
noncomputable def binomExp (c : ℕ → ℝ) (q : ℝ) (k : ℕ) : ℝ :=
  q * ∑ j ∈ Finset.range k, ((k - 1).choose j : ℝ) * q ^ j * (1 - q) ^ (k - 1 - j) * c (1 + j)

end BernoulliPoA
