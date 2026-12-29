import Mathlib
import Definitions.Def_QAlgorithms_ClassicalStringComputability
import Definitions.Def_QAlgorithms_ClassicalUnaryInput

set_option autoImplicit false

namespace QiOPoQ

open QAlgorithms.Complexity

/-- **Notation 4.1, fourth bullet: the number of parallel repetitions.** arXiv:2609.40289,
Notation 4.1, p.17: "We will denote the number of parallel repetitions by t := t(λ), and will set
t ≤ poly(λ), t ≥ Ω(λ) to ensure negligible soundness error."

**Formalization Note.** `t(λ)` is computable from `1^λ` in polynomial time (the challenger and
the verifier need it), `t ≤ p(λ)` for a polynomial `p`, and `Ω(λ)` is `∃ c > 0, t(λ) ≥ cλ` for all
large `λ`. -/
def IsAdmissibleRounds (t : ℕ → ℕ) : Prop :=
  PolyTimeComputable (fun w => unary (t w.length)) ∧ (∃ p : Polynomial ℕ, ∀ n, t n ≤ p.eval n) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c * n ≤ t n

end QiOPoQ
