import Definitions.Def_WildeQIT_QChannel

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, §5.2 (isometric extension), used in §13.5, p. 412, and §13.6, p. 416
(`U^N_{A′→BE}`).
-/

open Matrix

namespace WildeQIT.Degradable

/-- **Canonical isometric extension `U^N_{A′→BE}`** of a channel given by Kraus operators
(Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, §5.2.2, and pp. 412, 416): `U^N = ∑ᵢ Kᵢ ⊗ |i⟩_E`, an operator from `A′` to `BE` whose
environment `E` has one basis vector per Kraus operator. It satisfies `U†U = I` by the
completeness relation, and `Tr_E(U ρ U†) = N(ρ)`.

**Formalization Note.** `E` is the Kraus index type `N.ι`, the right factor of `b × N.ι`. Every
other isometric extension of `N` differs from this one by an isometry on the environment, which
changes none of the entropies used in this chapter. -/
def isometricExtension {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (N : QChannel a b) :
    Matrix (b × N.ι) a ℂ :=
  Matrix.of fun yi x => N.K yi.2 yi.1 x

end WildeQIT.Degradable
