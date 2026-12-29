import Mathlib
import Definitions.Def_WalledBrauer_Blocks_Algebra

namespace DotySW.Deranged

open WalledBrauer.Blocks

/-- **The walled Brauer algebra `B^{(n)}_{r,s}` over `ℂ`.**
Doty, *New versions of Schur-Weyl duality*, arXiv:0704.1877v1, §3.1, unnumbered, p. 7, and §3.4, p. 9.

The algebra with basis the `(r, s)`-diagrams, in which a product of diagrams is stacking and each
interior loop gives a factor `n`.

**Formalization Note** The paper's `B^{(x)}_{r,s}` over `R[x]`, specialised at `x = n` over `ℂ`
(the setting of §3.4), is the published `WalledBrauerAlgebra ℂ r s n`. -/
abbrev WB (n r s : ℕ) : Type := WalledBrauerAlgebra ℂ r s (n : ℂ)

end DotySW.Deranged
