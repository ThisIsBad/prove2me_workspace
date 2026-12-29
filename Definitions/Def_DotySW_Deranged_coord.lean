import Mathlib
import Definitions.Def_DotySW_Deranged_WB

namespace DotySW.Deranged

open WalledBrauer.Blocks

/-- **The coefficient of a diagram in an element of `B^{(n)}_{r,s}`.**
Doty, *New versions of Schur-Weyl duality*, arXiv:0704.1877v1, §3.1, unnumbered, p. 7.

`coord x D` is the coefficient of the diagram `D` in `x`.

**Formalization Note** `WalledBrauerAlgebra` is realised by left multiplications on the free module
on the diagrams, and `leftMul A` sends the identity diagram to `A` with no loops. So the
coefficient of `D` in `x` is the entry of the matrix of `x` at row `D`, column the identity diagram
(the column of the identity diagram is `x` applied to the unit). -/
noncomputable def coord {n r s : ℕ} (x : WB n r s) (D : WalledDiagram r s) : ℂ :=
  (show ↥(walledBrauerSubalgebra ℂ r s (n : ℂ)) from x).1 D (WalledDiagram.one r s)

end DotySW.Deranged
