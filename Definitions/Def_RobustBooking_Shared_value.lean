import Mathlib

namespace RobustBooking.Shared

/-- The reference price formation mechanism (1) of Popescu and Wu (2007), p. 417:
`r_0 = r₀` and `r_{t+1} = α r_t + (1 − α) p_t` for a price sequence `p`. -/
def refPath (α r₀ : ℝ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => r₀
  | t + 1 => α * refPath α r₀ p t + (1 - α) * p t

/-- The value function of the sequence problem on p. 417:
`V(r₀) = sup_{p_t ∈ P} ∑_{t ≥ 0} β^t Prof(p_t, r_t)` subject to (1), where `P = [0, p̄]`.
The supremum is over all price sequences with values in `P = Set.Icc 0 pbar` (a nonempty
index type); the per-period profit `Prof` is a parameter, so the same definition serves the
loss-neutral problem (2) and the problems (K), (P_θ), (P_L), (P_G) of §5.
For `r₀ ∈ P` the reference path stays in `P`, and under Assumption 1 the discounted sums are
summable and uniformly bounded, so this is the true supremum. -/
noncomputable def value (Prof : ℝ → ℝ → ℝ) (α β pbar r₀ : ℝ) : ℝ :=
  ⨆ p : ℕ → Set.Icc (0 : ℝ) pbar,
    ∑' t : ℕ, β ^ t * Prof (p t) (refPath α r₀ (fun s => (p s : ℝ)) t)

end RobustBooking.Shared
