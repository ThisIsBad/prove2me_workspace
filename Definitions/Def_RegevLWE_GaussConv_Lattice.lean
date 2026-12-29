import Mathlib
import Definitions.Def_RegevLWE_GaussConv_Gaussian

namespace RegevLWE.GaussConv

/-- The dual lattice `L* = {y ∈ ℝⁿ | ∀ x ∈ L, ⟨x, y⟩ ∈ ℤ}` (p. 34:17). -/
noncomputable abbrev dual {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) L

/-- The Gaussian mass of a lattice coset, `ρ_s(L + c) = ∑_{x ∈ L} ρ_s(x + c)` (p. 34:15). -/
noncomputable def rhoCoset {n : ℕ} (s : ℝ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑' x : L, rho s ((x : EuclideanSpace ℝ (Fin n)) + c)

/-- The shifted Gaussian mass of a lattice, `ρ_{s,c}(L) = ∑_{x ∈ L} ρ_s(x - c)` (p. 34:15). -/
noncomputable def rhoShiftLattice {n : ℕ} (s : ℝ) (c : EuclideanSpace ℝ (Fin n))
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∑' x : L, rhoShift s c (x : EuclideanSpace ℝ (Fin n))

/-- The Gaussian mass of the nonzero dual vectors, `ρ_s(L* \ {0}) = ∑_{y ∈ L*, y ≠ 0} ρ_s(y)`. -/
noncomputable def rhoDualNonzero {n : ℕ} (s : ℝ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    ℝ :=
  ∑' y : {y : dual L // y ≠ 0}, rho s ((y : dual L) : EuclideanSpace ℝ (Fin n))

/-- The smoothing parameter (Definition 2.10, p. 34:19): `η_ε(L)` is the least `s > 0` with
`ρ_{1/s}(L* \ {0}) ≤ ε`, written as the infimum of the set of such `s`. -/
noncomputable def smoothingParam {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    ℝ :=
  sInf {s : ℝ | 0 < s ∧ rhoDualNonzero (1 / s) L ≤ ε}

/-- The discrete Gaussian distribution `D_{L+u,r}` on the coset `L + u` (p. 34:16, Eq. (6)):
mass `ρ_r(y) / ρ_r(L + u)` at `y ∈ L + u`, and `0` off the coset. -/
noncomputable def discreteGaussian {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Set.indicator {z | z - u ∈ L} (fun z => rho r z / rhoCoset r L u) y

/-- The density of the distribution `Y` of Claim 3.9 (p. 34:25): sample `y` from `D_{L+u,r}` and
add an independent noise vector with density `ν_s`, so
`Y(x) = ∑_{y ∈ L+u} D_{L+u,r}(y) ν_s(x - y)`. -/
noncomputable def Ydensity {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) (r s : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑' v : L, discreteGaussian L u r ((v : EuclideanSpace ℝ (Fin n)) + u) *
    nu s (x - ((v : EuclideanSpace ℝ (Fin n)) + u))

end RegevLWE.GaussConv
