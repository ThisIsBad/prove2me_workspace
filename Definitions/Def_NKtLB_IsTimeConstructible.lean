import Mathlib
import Definitions.Def_NKtLB_Machine

namespace NKtLB

/-- **Time-constructible functions** (hypothesis of Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Lemma 45, p.30; standard, not defined in
the paper): some machine on input `1^n` outputs `1^{T(n)}` within `c·T(n) + c` steps. -/
def IsTimeConstructible (T : ℕ → ℕ) : Prop :=
  ∃ (M : Machine) (c : ℕ), ∀ n : ℕ,
    M.Computes (c * T n + c) (List.replicate n true) (List.replicate (T n) true)

end NKtLB
