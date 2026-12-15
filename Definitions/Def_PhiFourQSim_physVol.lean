import Mathlib

set_option autoImplicit false

namespace PhiFourQSim

/-- **Physical volume of the lattice** `𝒱 = V a^d`, where `V` is the number of lattice sites,
`a` the lattice spacing and `d` the number of spatial dimensions
(Jordan, Lee, Preskill, *Quantum Algorithms for Quantum Field Theories*, arXiv:1111.3633v2,
p. 11 (`V = 𝒱/a^d`) and Proposition 4, p. 26 ("where V is the physical volume")).

**Formalization Note** The lattice is any finite type `Ω` of sites; `Fintype.card Ω` is the
number of sites (`V = L̂^d` for the periodic lattice `aℤ^d_L̂` of p. 5). -/
noncomputable def physVol (Ω : Type*) [Fintype Ω] (a : ℝ) (d : ℕ) : ℝ :=
  (Fintype.card Ω : ℝ) * a ^ d

end PhiFourQSim
