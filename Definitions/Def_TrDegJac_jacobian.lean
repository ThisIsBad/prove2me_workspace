import Mathlib
import Definitions.Def_TrDegJac_RatFn

set_option autoImplicit false

namespace TrDegJac

/-- **The Jacobian matrix over `F(x)`** — Forbes and Staicu, *Approximating Transcendence Degree in
Medium Characteristic*, STOC 2027 submission (manuscript sha256 3ab72a42…), Definition 4.5, p.26:
"the Jacobian of f₁, …, f_m is the n × m matrix Jac_x(f) ∈ F[x]^{n×m} where Jac_x(f)_{i,j} := ∂_{x_i}(f_j)."

Rows are indexed by the variables `x_i`, columns by the polynomials `f_j`.

**Formalization Note.** The entries `∂f_j/∂x_i ∈ F[x]` are mapped into the fraction field
`F(x) = RatFn F n`, so that `Matrix.rank` of `jacobian f` is the paper's `rank_{F(x)} Jac_x(f)`
(rank over the field of rational functions, not over `F[x]` and not at a point). The family may be
indexed by any type `ι`. -/
noncomputable def jacobian {F : Type*} [Field F] {n : ℕ} {ι : Type*}
    (f : ι → MvPolynomial (Fin n) F) : Matrix (Fin n) ι (RatFn F n) :=
  fun i j => toRatFn (MvPolynomial.pderiv i (f j))

end TrDegJac
