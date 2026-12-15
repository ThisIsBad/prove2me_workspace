import Mathlib

/-!
Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1, §2.3.3, pp. 57–58: strings of length `k` over the alphabet
`A = {1, …, d}`, their frequency (type), the type classes `S_f` and the string product
`S_f ∗ S_g` of (2.50).

**Formalization Note** The alphabet `A = {1, …, d}` is `Fin d`, a string of length `k` over an
alphabet `β` is a function `Fin k → β`, and the pair alphabet `A × A` is `Fin d × Fin d`.
(2.50) prints `x ∈ S_g, y ∈ S_g`; the string product is formalized with `x ∈ S_f, y ∈ S_g`
(the sentence after (2.50) and Example 2.1 take one string from each set).
-/

set_option autoImplicit false

namespace BipartiteQS.Classical

/-- The frequency (type) of a string `x ∈ β^{×k}`: `freq x b` is the number of positions `i`
with `x i = b`, i.e. symbol `b` occurs `freq x b` times in `x` (p. 57). -/
def freq {β : Type} [Fintype β] [DecidableEq β] {k : ℕ} (x : Fin k → β) : β → ℕ :=
  fun b => (Finset.univ.filter fun i => x i = b).card

/-- The type class `S_f ⊆ β^{×k}`: the set of strings of length `k` with frequency `f` (p. 58). -/
def typeClass {β : Type} [Fintype β] [DecidableEq β] (k : ℕ) (f : β → ℕ) : Finset (Fin k → β) :=
  Finset.univ.filter fun x => freq x = f

/-- The string product (2.50): `S_f ∗ S_g = {(x₁y₁, …, x_ky_k) | x ∈ S_f, y ∈ S_g}`, a set of
strings of length `k` over the pair alphabet `A × A` (p. 58). -/
def stringProduct {d k : ℕ} (Sf Sg : Finset (Fin k → Fin d)) : Finset (Fin k → Fin d × Fin d) :=
  (Sf ×ˢ Sg).image fun p => fun i => (p.1 i, p.2 i)

end BipartiteQS.Classical
