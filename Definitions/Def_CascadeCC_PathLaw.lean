import Mathlib

namespace CascadeCC

/-- The first `t` outcomes of a path `ω` of length `N`, oldest first. At `t = 0` it is the empty
history, and at `t ≥ N` it is the whole path. -/
def pathPrefix {O : Type*} {N : ℕ} (ω : Fin N → O) (t : ℕ) : List O :=
  (List.ofFn ω).take t

/-- The mass of a path `ω` under an adaptive decision rule `π : List O → A`, which maps the outcomes
seen so far, oldest first, to an action, and a kernel `P`, where `P a o` is the probability of outcome
`o` under action `a`: the product over the periods of the one-period probabilities.

**Formalization Note** This is the general finite-horizon, finite-outcome adaptive law, used for the
paper's non-anticipating policies (SSRN abstract_id=3362921, p.11): a rule that sees only the list of
past outcomes is non-anticipating by construction. No normalization is built in. -/
noncomputable def pathMass {A O : Type*} {N : ℕ} (P : A → O → ℝ) (π : List O → A)
    (ω : Fin N → O) : ℝ :=
  ∏ t : Fin N, P (π (pathPrefix ω t)) (ω t)

/-- The expectation of a function of the path under `pathMass`: a finite sum over all paths. -/
noncomputable def pathExpect {A O : Type*} [Fintype O] {N : ℕ} (P : A → O → ℝ) (π : List O → A)
    (f : (Fin N → O) → ℝ) : ℝ :=
  ∑ ω : Fin N → O, pathMass P π ω * f ω

end CascadeCC
