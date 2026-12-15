import Mathlib

namespace StochAutoreg

/-- `F_J(t) = Pr{Bin(J, 1/2 + t) > J/2}`, the finite binomial sum over `k` with `2k > J`.
Doron-Arad–Mehalel–Mossel, *Stochastic Autoregressive Learning*, arXiv:2608.07224, §7 "Majority amplification", p.14. -/
noncomputable def majF (J : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ (Finset.range (J + 1)).filter (fun k => J < 2 * k),
    (J.choose k : ℝ) * (1 / 2 + t) ^ k * (1 / 2 - t) ^ (J - k)

end StochAutoreg
