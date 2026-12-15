import Mathlib
import Definitions.Def_EuclidSPAgg_Mech
open RBMSensitivity (E)

namespace EuclidSPAgg

/-- Strategyproofness, display (2.1) (Jia, *Strategyproof Aggregation in Euclidean Spaces: Rigidity and Median Optimality*, arXiv:2609.19394 (held version, sha256 891e6125…), Section 2.1, p.8 (PDF p.10)):
`‖a − f(a, x₋ᵢ)‖ ≤ ‖a − f(b, x₋ᵢ)‖` for every agent `i`, every `a, b ∈ E` and every profile of
the other agents.

**Formalization Note** `Function.update x i a` is the profile `(a, x₋ᵢ)`; the value `x i` is
overwritten, so `x` ranges over all `x₋ᵢ`. For a ternary rule `H : E³ → E` this is the paper's
"strategyproof in each argument" (Lemma 3.1, Definition 3.4, Theorem 4.1). -/
def IsStrategyproof {n d : ℕ} (f : Mech n d) : Prop :=
  ∀ (i : Fin n) (x : Fin n → E d) (a b : E d),
    ‖a - f (Function.update x i a)‖ ≤ ‖a - f (Function.update x i b)‖

end EuclidSPAgg
