import Mathlib
import Definitions.Def_WalledBrauer_Blocks_Algebra
import Definitions.Def_DotySW_Deranged_Op

namespace DotySW.Deranged

open WalledBrauer.Blocks

/-- **The operator of an `(r, s)`-diagram on `V^{r,s}`.**
Doty, *New versions of Schur-Weyl duality*, arXiv:0704.1877v1, §2.2, unnumbered, p. 5, and §3.4, unnumbered, p. 9.

The entry at row `i`, column `j` is `1` when the labelling of the diagram's vertices that puts `i`
on the top row and `j` on the bottom row is constant on every edge of `D`, and `0` otherwise.
This is the Brauer action of `B^{(n)}_{r+s}` on `V^{⊗(r+s)}` restricted to walled diagrams: a
vertical edge is an identification of tensor positions, a bottom arc a contraction, and a top arc
the insertion of `∑ₘ eₘ ⊗ e*ₘ`.

**Formalization Note** Top row = output (row index), bottom row = input (column index). The
identification `V ≃ V*` "on restriction to `O_n`" of p. 9 is `e_i ↔ e*_i`, which is why the same
formula serves the last `s` positions. -/
def diagOp (n : ℕ) {r s : ℕ} (D : WalledDiagram r s) : Op n (r + s) :=
  Matrix.of fun i j => if ∀ x, Sum.elim i j x = Sum.elim i j (D.1 x) then 1 else 0

end DotySW.Deranged
