import Definitions.Def_DataValidation_transReduction

set_option autoImplicit false

namespace DataValidation

/-- `R` is **obtainable** from `E`: its elements can be ordered `e₁, …, e_k` so that
`e₁ ∈ R(E)` and `e_t ∈ R(E ∖ {e₁, …, e_{t-1}})` for every `t ∈ {2, …, k}`. arXiv:2611.06773
(sha256 6595f819…), §3, p.6.

**Formalization Note.** The order is a duplicate-free list `l`; `l.take i` holds the edges before
position `i`, and `i = 0` is the page's condition `e₁ ∈ R(E)`. Membership in the transitive reduction
forces `R ⊆ E`. The empty set is obtainable. -/
def Obtainable {V : Type*} [DecidableEq V] (E R : Finset (V × V)) : Prop :=
  ∃ l : List (V × V), l.Nodup ∧ l.toFinset = R ∧
    ∀ (i : ℕ) (hi : i < l.length), l[i] ∈ transReduction (E \ (l.take i).toFinset)

end DataValidation
