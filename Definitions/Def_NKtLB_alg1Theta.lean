import Mathlib
import Definitions.Def_NKtLB_alg1N

namespace NKtLB

/-- **The thresholds `θ_i = γ N_i` of Algorithm 1** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Algorithm 1, p.75, lines 2 and 11). -/
noncomputable def alg1Theta (γ : ℝ) (n i : ℕ) : ℝ := γ * alg1N γ n i

end NKtLB
