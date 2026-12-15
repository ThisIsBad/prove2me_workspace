import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic

namespace LoPopescuCC.Dilution

/-- **`d` singlets `Φ^d`** (Lo, Popescu, arXiv:quant-ph/9902045v2, Eq. (8), p. 4: "where Φ denotes
a singlet state"; Eq. (9), p. 5): the vector `((|01⟩ − |10⟩)/√2)^{⊗d}`, with Alice's `d` halves in
the first index and Bob's in the second. Its amplitude at `(x, y)` is
`2^{−d/2} (−1)^{#{i : x_i = 1}}` when `y` is the bitwise complement of `x`, and `0` otherwise.

**Formalization Note** The bit `true` is `|1⟩`, and the sign is the one of the singlet with Alice's
bit first. `singletPow 0` is the scalar `1`. -/
noncomputable def singletPow (d : ℕ) : EuclideanSpace ℂ (QAlgorithms.Qubits d × QAlgorithms.Qubits d) :=
  WithLp.toLp 2 fun z =>
    if ∀ i, z.2 i = !z.1 i then
      ((Real.sqrt (2 ^ d))⁻¹ : ℂ) * (-1) ^ (Finset.univ.filter fun i => z.1 i = true).card
    else 0

end LoPopescuCC.Dilution
