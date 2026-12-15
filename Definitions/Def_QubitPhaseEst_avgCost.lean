import Mathlib
import Definitions.Def_QubitPhaseEst_phaseShift

open scoped Matrix

namespace QubitPhaseEst

/-- **The averaged cost of a covariant measurement.** arXiv:quant-ph/0411133v3, Sec. II, Eq. (3)
with `P(dφ′)` of Eq. (4), p. 2:
`⟨C⟩ = ∫_0^{2π} dφ/2π ∫_0^{2π} dφ′/2π C(φ − φ′) Tr[U_φ R U_φ† U_φ′ ξ U_φ′†]`.

**Formalization Note.** `Tr[…]` is real for Hermitian `R`, `ξ`; `.re` makes the integrand real for
all matrices and changes no instance of the paper. The averaged cosine `⟨c⟩` of Eq. (9) is
`avgCost Real.cos R ξ`. It is deliberately defined by the double integral, not by Eq. (10). For the
costs used here the integrand is continuous, so no junk value of the integral occurs. -/
noncomputable def avgCost {N : ℕ} (C : ℝ → ℝ) (R ξ : Matrix (Qb N) (Qb N) ℂ) : ℝ :=
  (1 / (2 * Real.pi)) ^ 2 * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ φ' in (0 : ℝ)..(2 * Real.pi),
    C (φ - φ') * (Matrix.trace (phaseShift N φ * R * (phaseShift N φ)ᴴ *
      (phaseShift N φ' * ξ * (phaseShift N φ')ᴴ))).re

end QubitPhaseEst
