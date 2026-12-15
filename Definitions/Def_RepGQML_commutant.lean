import Mathlib

namespace RepGQML

/-- The **commutant** of an algebra `A` of operators: the operators commuting with every element of
`A` (Ragone et al., *Representation Theory for Geometric Quantum Machine Learning*, arXiv:2210.07980v2, Definition 17, p.28: `C(A) := {B : [A, B] = 0, ∀ A ∈ A}`).

**Formalization Note** The page's matrix algebra is a subalgebra of `Module.End k H`, and the set is
Mathlib's centralizer, which is again a subalgebra. -/
def commutant {k H : Type*} [Field k] [AddCommGroup H] [Module k H]
    (A : Subalgebra k (Module.End k H)) : Subalgebra k (Module.End k H) :=
  Subalgebra.centralizer k (A : Set (Module.End k H))

end RepGQML
