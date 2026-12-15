import Mathlib

namespace DuanEP.Pure

/-- The function `f_j^{(m)} = (j + m − 1)! / (j! (m − 1)!)` of Eqs. (2) and (3)
(Duan, Giedke, Cirac, Zoller, *Entanglement purification of Gaussian continuous variable quantum states*, arXiv:quant-ph/9912017v2, p. 2, first line), written as the binomial coefficient `C(j + m − 1, j)`.

**Formalization Note** The binomial form is the paper's factorial quotient for `m ≥ 1`
(proved in the milestone `joint_state_decomposition`, together with the fact that it counts the
`m`-tuples of occupations with sum `j`). At `m = 0`, where the paper's formula is undefined,
`fCount 0 j` is `1` for `j = 0` and `0` otherwise. -/
def fCount (m j : ℕ) : ℕ := (j + m - 1).choose j

end DuanEP.Pure
