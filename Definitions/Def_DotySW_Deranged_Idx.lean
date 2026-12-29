import Mathlib

namespace DotySW.Deranged

/-- **Basis labels of a tensor space with `N` positions.**
Doty, *New versions of Schur-Weyl duality*, arXiv:0704.1877v1, §3.4, unnumbered, p. 9.

`Idx n N` labels the standard basis of `N` tensor positions over `V = ℂ^n`. For mixed tensor
space `V^{r,s}` (with `N = r + s`) the label `u` stands for
`e_{u 0} ⊗ ⋯ ⊗ e_{u (r-1)} ⊗ e*_{u r} ⊗ ⋯ ⊗ e*_{u (r+s-1)}`.

**Formalization Note** Positions are 0-based; the paper's position `-j` (`1 ≤ j ≤ s`) is the
0-based position `r + j - 1` (`Fin.natAdd r`). A vector of `V^{r,s}` is a function
`Idx n (r + s) → ℂ` of coordinates in this basis. -/
abbrev Idx (n N : ℕ) : Type := Fin N → Fin n

end DotySW.Deranged
