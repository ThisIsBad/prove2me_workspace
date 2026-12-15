import Mathlib

/-!
# Homogeneous components, constants, affine, linear and quadratic forms

Spiizer, *Partial Homogenization and the Structure of Optimal Algebraic Algorithms*,
STOC 2027 submission, §A.1 (p. 12) and §1.3 (p. 4).

Polynomials are formal: elements of `MvPolynomial (Fin N) R` in the variables `z = (z_0, …, z_{N-1})`
over a commutative ring `R` with `1`. `P^{[i]}` is Mathlib's `homogeneousComponent i P`.
-/

namespace PartialHomog.Threshold

open MvPolynomial

variable {R : Type*} [CommRing R] {N : ℕ}

/-- `P^{[≥d]} = ∑_{i ≥ d} P^{[i]}`: the part of `P` of degree at least `d` (§A.1). -/
noncomputable def partGe (d : ℕ) (P : MvPolynomial (Fin N) R) : MvPolynomial (Fin N) R :=
  ∑ i ∈ (Finset.range (P.totalDegree + 1)).filter (fun i => d ≤ i), homogeneousComponent i P

/-- `P^{[≤d]} = ∑_{i ≤ d} P^{[i]}`: the part of `P` of degree at most `d` (§A.1). -/
noncomputable def partLe (d : ℕ) (P : MvPolynomial (Fin N) R) : MvPolynomial (Fin N) R :=
  ∑ i ∈ Finset.range (d + 1), homogeneousComponent i P

/-- `P` is a constant polynomial: `P = c` for some `c ∈ R`. -/
def IsConstPoly (P : MvPolynomial (Fin N) R) : Prop :=
  ∃ c : R, P = C c

/-- `P` is affine: of total degree at most one (a constant plus a linear form). -/
def IsAffine (P : MvPolynomial (Fin N) R) : Prop :=
  P.totalDegree ≤ 1

/-- A linear form: a homogeneous polynomial of degree one (the zero polynomial included). -/
def IsLinearForm (P : MvPolynomial (Fin N) R) : Prop :=
  P.IsHomogeneous 1

/-- A quadratic form: a homogeneous polynomial of degree two (the zero polynomial included). -/
def IsQuadraticForm (P : MvPolynomial (Fin N) R) : Prop :=
  P.IsHomogeneous 2

/-- A quadratic map `ϕ = (ϕ_0, …, ϕ_{K-1})`: every coordinate is a quadratic form (§1.3). -/
def IsQuadraticMap {K : ℕ} (ϕ : Fin K → MvPolynomial (Fin N) R) : Prop :=
  ∀ s, IsQuadraticForm (ϕ s)

/-- The span `W = span_R {ϕ_0, …, ϕ_{K-1}}` of the coordinates of `ϕ`. -/
noncomputable def spanW {K : ℕ} (ϕ : Fin K → MvPolynomial (Fin N) R) : Submodule R (MvPolynomial (Fin N) R) :=
  Submodule.span R (Set.range ϕ)

end PartialHomog.Threshold
