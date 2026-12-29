import Mathlib
import Definitions.Def_NKtLB_alg1
import Definitions.Def_NKtLB_alg1Theta

namespace NKtLB

/-- **The output of Algorithm 1** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Algorithm 1, p.75, lines 19–22): `s_{i₀}` for the first
`i₀ ≥ 2` with `θ_{i₀} > n/(2 − 2γ′)`, `γ′ = (γ + 1/2)/2`; `none` (`⊥`) if there is no such `i₀` or
`s_{i₀} = ⊥`. -/
noncomputable def alg1Out (F : PRGFamily) (L : Set (List Bool)) (γ : ℝ) (b n : ℕ) :
    Option (List Bool) := by
  classical
  exact if h : ∃ i : ℕ, 2 ≤ i ∧ (n : ℝ) / (2 - 2 * ((γ + 1 / 2) / 2)) < alg1Theta γ n i then
    alg1 F L γ b n (Nat.find h) else none

end NKtLB
