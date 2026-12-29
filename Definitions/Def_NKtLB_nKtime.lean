import Mathlib
import Definitions.Def_NKtLB_NondetOutputs

namespace NKtLB

/-- **`nK^{t,O}(x | y; r)`, nondeterministic `t`-time-bounded Kolmogorov complexity** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026),
Definition 17, p.23):
`nK^t(x | y; r) = min_{Π ∈ {0,1}^*} { |Π| : ∀w ∈ {0,1}^t, Π(y; w; r) outputs x or ⊥ in t steps;
∃w ∈ {0,1}^t, Π(y; w; r) outputs x in t steps }`, with the oracle versions "easily generalized"
(p.22). `nK^t(x | y) = nK^t(x | y; ε)`.

**Formalization Note.** Value in `ℕ∞`, `⊤` when no program qualifies. `ℓ` restricts query lengths
(`⊤`: none). -/
noncomputable def nKtime (U : Machine) (O : Set (List Bool)) (ℓ : ℕ∞) (t : ℕ)
    (x y r : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : NondetOutputs U O ℓ p y r t x), (p.length : ℕ∞)

end NKtLB
