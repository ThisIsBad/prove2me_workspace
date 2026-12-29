import Mathlib
import Definitions.Def_DotySW_Deranged_Idx

namespace DotySW.Deranged

/-- **Operators on a tensor space with `N` positions.**
Doty, *New versions of Schur-Weyl duality*, arXiv:0704.1877v1, §3.4, unnumbered, p. 9.

`Op n N` is the matrix algebra of `End(V^{⊗N})` in the basis `Idx n N`.

**Formalization Note** Row index = output, column index = input; operators act on coordinate
vectors by `Matrix.mulVec`. -/
abbrev Op (n N : ℕ) : Type := Matrix (Idx n N) (Idx n N) ℂ

end DotySW.Deranged
