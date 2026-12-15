import Mathlib

set_option autoImplicit false

namespace TrDegJac

/-- **The rational function field `F(x₁, …, x_n)`** — Forbes and Staicu, *Approximating
Transcendence Degree in Medium Characteristic*, STOC 2027 submission (manuscript sha256
3ab72a42…), §2.1, p.7: "We will use F(x) to denote the fraction field of the polynomial ring F[x]."

**Formalization Note.** The polynomial ring `F[x₁, …, x_n]` is `MvPolynomial (Fin n) F` (variables
indexed from `0`), and `F(x)` is its `FractionRing`. -/
abbrev RatFn (F : Type*) [Field F] (n : ℕ) : Type _ := FractionRing (MvPolynomial (Fin n) F)

/-- The inclusion `F[x] → F(x)` of a polynomial into the rational function field (§2.1, p.7). -/
noncomputable abbrev toRatFn {F : Type*} [Field F] {n : ℕ} (q : MvPolynomial (Fin n) F) :
    RatFn F n :=
  algebraMap (MvPolynomial (Fin n) F) (RatFn F n) q

end TrDegJac
