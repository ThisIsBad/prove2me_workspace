import Mathlib
import Definitions.Def_TrDegJac_RatFn
import Definitions.Def_TrDegJac_jacobian
import Definitions.Def_TrDegJac_adjoinFamily

set_option autoImplicit false

namespace TrDegJac

/-- **Separability step in the proof of Theorem 4.12** — Forbes and Staicu, *Approximating Transcendence Degree in Medium Characteristic*, STOC 2027
submission (manuscript sha256 3ab72a42…), Proof of Theorem 4.12, pp.29–30:
"[F(h, x_i) : F(h)] ≤ … < p" (p.29), then "By Proposition 4.4, there exists a minimum degree
non-zero polynomial P_i ∈ F(h)[z] with deg_z P_i < p, … This implies e_i ∈ col-span_{F(x)} Jac_x(h)"
(p.30).

If `char F = p` is prime and the degree of `F(h, x_i)` over `F(h)` is less than `p`, then the
standard basis vector `e_i` lies in the column span over `F(x)` of the Jacobian of `h`.

**Formalization Note.** `h` is any finite family of polynomials (`Fin N → F[x]`); the paper's `h` is
`g ∪ B ∪ {x₁, …, x_{k−1}}`, but the step uses nothing about it. `[F(h, x_i) : F(h)]` is the
`Module.rank` of `IntermediateField.adjoin F(h) {x_i}` over `F(h)`, a cardinal, so the hypothesis
includes finiteness. The column span is the range of `v ↦ Jac(h) · v` over `F(x)`, and `e_i` is
`Pi.single i 1`. -/
theorem basis_vector_mem_jacobian_span {F : Type*} [Field F] (p : ℕ) [CharP F p] (hp : p.Prime)
    {n N : ℕ} (h : Fin N → MvPolynomial (Fin n) F) (i : Fin n)
    (hdeg : Module.rank (adjoinFamily h)
        (IntermediateField.adjoin (adjoinFamily h) {toRatFn (MvPolynomial.X i : MvPolynomial (Fin n) F)}) < (p : Cardinal)) :
    (Pi.single i 1 : Fin n → RatFn F n) ∈ LinearMap.range (jacobian h).mulVecLin := by sorry

end TrDegJac

