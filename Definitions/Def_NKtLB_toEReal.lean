import Mathlib

namespace NKtLB

/-- **`ℕ∞`-valued complexities as extended reals**: `k ↦ k`, `⊤ ↦ ⊤`. Used to compare a complexity
(`⊤` when no program qualifies) with real-valued bounds such as `m + C · log³ n`
(Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), §12, pp.67–77).

**Formalization Note.** Only `⊤ + a` and `⊤ - a` with `a` real occur in the statements; both are
`⊤`, so "`rK(x) = ∞`" makes an upper bound on `rK(x)` false and a hypothesis
"`m ≤ rK(x) - a`" true, as for the paper's `min ∅ = ∞`. -/
noncomputable def toEReal (a : ℕ∞) : EReal := ((a : ENNReal) : EReal)

end NKtLB
