import Mathlib

open Set

namespace StrategicObfuscation.Supplement

/-- **The investment environment of §4: the cost distribution `F` and the probabilities `µ0`, `µS`.**
Figueroa & Lemus, *The Benefit of the Doubt: Decision Making under Strategic Obfuscation*,
SSRN 3840423 (version of April 4, 2022), §4, pp.14–15 (PDF pp.14–15): "An applicant is
characterized by her investment cost k ∼ F[0, A], with F continuously differentiable with density f.
Each applicant observes k before making an investment decision that increases the probability of
finding a good idea from µ0 to µS."

* `F` is the cumulative distribution function of a cost supported on `[0, A]`: it vanishes on
  `(−∞, 0]`, equals `1` on `[A, ∞)`, is nondecreasing, and is continuously differentiable on `[0, A]`
  (its derivative there is the density `f`);
* investing raises the probability of a good idea from `µ0` to `µS`, with `0 ≤ µ0 < µS ≤ 1`.

**Formalization Note** `F` is a function on all of `ℝ` so that `F(k∗)` makes sense for every
threshold `k∗` of (7). "Density" means no atom at `0`, hence `F 0 = 0`. Differentiability on the
closed interval is one-sided at the endpoints. `µ0 < µS` is what "increases" says; `µ0, µS ∈ [0, 1]`
because they are probabilities. -/
structure IsInvestmentEnvironment (F : ℝ → ℝ) (A μ0 μS : ℝ) : Prop where
  /-- The support `[0, A]` is a nondegenerate interval. -/
  pos : 0 < A
  /-- `F` is nondecreasing. -/
  monotone : Monotone F
  /-- No mass below `0`. -/
  eq_zero : ∀ k, k ≤ 0 → F k = 0
  /-- All mass at or below `A`. -/
  eq_one : ∀ k, A ≤ k → F k = 1
  /-- `F` is continuously differentiable on `[0, A]`, with density `f = F'`. -/
  contDiffOn : ContDiffOn ℝ 1 F (Icc 0 A)
  /-- `µ0` is a probability. -/
  mu0_nonneg : 0 ≤ μ0
  /-- Investing raises the probability of a good idea. -/
  mu0_lt_muS : μ0 < μS
  /-- `µS` is a probability. -/
  muS_le_one : μS ≤ 1

end StrategicObfuscation.Supplement
