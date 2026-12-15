import Mathlib
import Definitions.Def_LocalDOvS_SUS_Step

namespace LocalDOvS.SUS

/-- A (deterministic, sequential) simulation-optimization algorithm (Zhang–Zheng–Lavaei,
arXiv:2012.02427v2, Definition 1, p.9, and Definition 2, p.10): a rule that maps the history of
the evaluations made so far — the list of `(decision, observed output)` pairs, in order — to the
next `Step`.

**Formalization Note.** The algorithm sees only the outputs, never `f` or the laws; it may depend
on the problem parameters `N, σ, ε, δ` through its construction. Measurability and the range of
decisions are separate predicates (`IsMeasurableAlg`, `IsValidAlg`). -/
abbrev SeqAlg : Type := List (ℕ × ℝ) → Step

end LocalDOvS.SUS
