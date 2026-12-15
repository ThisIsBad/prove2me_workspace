import Mathlib
import Definitions.Def_QubitPhaseEst_phaseShift

open scoped Matrix ComplexOrder

namespace QubitPhaseEst

/-- **Seed of a covariant phase POVM.** arXiv:quant-ph/0411133v3, Sec. II, Eqs. (2), (4), p. 2: the
covariant POVM `P(dφ′) = U_φ′ ξ U_φ′† dφ′/2π` has seed `ξ ≥ 0`, and the normalization of (2) is
`∫_0^{2π} U_φ ξ U_φ† dφ/2π = I`.

**Formalization Note.** The positivity `P(dφ) ≥ 0` of (2) is the positivity `ξ ≥ 0` of the seed.
Matrices have no default norm in Mathlib, so the normalization is stated entrywise with complex
interval integrals; every integrand is continuous in `φ`, so no junk value of the integral occurs.
The normalization is deliberately stated by the integral, not by the matrix entries of `ξ`: that
characterization is the theorem `QubitPhaseEst.isSeed_iff`. -/
def IsSeed {N : ℕ} (ξ : Matrix (Qb N) (Qb N) ℂ) : Prop :=
  ξ.PosSemidef ∧ ∀ x y : Qb N,
    (1 / (2 * (Real.pi : ℂ))) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), (phaseShift N φ * ξ * (phaseShift N φ)ᴴ) x y =
      (1 : Matrix (Qb N) (Qb N) ℂ) x y

end QubitPhaseEst
