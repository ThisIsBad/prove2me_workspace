import Mathlib
import Definitions.Def_FermionModewise_IsCAR

open Matrix

namespace FermionModewise

/-- **Canonical family of modes** (Botero–Reznik, arXiv:quant-ph/0404176v3, p.3: "a certain choice
of mode basis `b̃_i = u_ij b_j + v_ij b_j†` preserving the fermion anticommutation algebra"):
`c` is a canonical family obtained from `b` if every `c_i` is a linear combination of the
`b_j` and `b_j†`, and the `c_i` again satisfy the canonical anticommutation relations.

**Formalization Note.** The new family is indexed by the same mode type `μ` as the old one (as many
new modes as old). No restriction to proper (determinant `+1`) transformations is made: p.4 of the
paper admits improper ones. The page prints `u_ij b_i`; the summation index is read as `j`. -/
def IsCanonicalFamily {ι μ : Type} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    (b c : μ → Matrix ι ι ℂ) : Prop :=
  IsCAR c ∧ ∃ u v : Matrix μ μ ℂ, ∀ i, c i = ∑ j, (u i j • b j + v i j • (b j)ᴴ)

end FermionModewise
