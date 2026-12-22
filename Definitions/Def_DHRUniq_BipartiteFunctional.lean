import Mathlib

namespace DHRUniq

/-- **A real functional on the states of all bipartite systems** (Donald, Horodecki, Rudolph, *The uniqueness theorem for entanglement measures*, arXiv:quant-ph/0105017v2, §5.1, p. 8: "a …
real-valued functional `E` defined on `Σ(H^A ⊗ H^B)` for all finite-dimensional Hilbert spaces
`H^A` and `H^B`"; §5.2, p. 9: "it might not even be required that the measure is defined except
on pure states").

**Formalization Note** `H^A = ℂ^a` and `H^B = ℂ^b` for finite types `a b : Type`, Alice's factor
first. The functional is a total function on all matrices over `a × b`; every condition of the
mission only reads it at density operators, and the pure-state conditions (P0)–(P5′′) only at
`|ψ⟩⟨ψ|` for a unit `ψ`, so a functional on pure states is any such function, its other values
being irrelevant. No nonnegativity is built in: Theorem 23 is about an arbitrary functional. -/
abbrev BipartiteFunctional : Type 1 :=
  ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b],
    Matrix (a × b) (a × b) ℂ → ℝ

end DHRUniq
