import Mathlib

namespace SilverRateLB

/-- **Gradient descent with a predetermined stepsize schedule.** `gdRun f H x₀` is the iterate
`x_n` obtained from `x₀` by the updates `x_t = x_{t−1} − h_t ∇f(x_{t−1})`, `1 ≤ t ≤ n`, where
`H = (h_1, …, h_n)`.

Ye, Liu, *Silver Rate Is (Almost) Optimal for Gradient Descent*, arXiv:2609.09152, §1, p. 3:
"Given a stepsize schedule H = (h1, ..., hn) ∈ [0,∞)^n fixed before the optimization begins, GD
proceeds via the iteration xt = xt−1 − ht∇f(xt−1), 1 ≤ t ≤ n."

**Formalization Note** The schedule is a `List ℝ` read left to right (position `t` of the list,
1-based, is `h_t`), so the intermediate iterate `x_t` is `gdRun f (H.take t) x₀`. `ℝ^d` is
`EuclideanSpace ℝ (Fin d)` and `∇` is Mathlib's `gradient`; every theorem that uses `gdRun`
assumes `f` differentiable, so `gradient f` is the true gradient. -/
noncomputable def gdRun {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (H : List ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  H.foldl (fun x h => x - h • gradient f x) x₀

end SilverRateLB
