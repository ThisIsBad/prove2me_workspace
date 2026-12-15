import Mathlib
import Definitions.Def_QubitPhaseEst_avgCost

open scoped Matrix ComplexOrder

namespace QubitPhaseEst

/-- **Eq. (5), corrected.** arXiv:quant-ph/0411133v3, Sec. II, Eq. (5), p. 2: the double integral (3)
reduces to one integral, `⟨C⟩ = ∫_0^{2π} dφ′/2π C(−φ′) Tr[R U_φ′ ξ U_φ′†]`.

**Formalization Note.** The printed (5) has `C(φ′)`; the correct argument is `−φ′`. The two agree
for the even costs (6), (7). The hypotheses on `C` say that it is a continuous function of an angle
difference; both costs of the paper are. Neither `R` nor `ξ` needs any property. -/
theorem eq_5 {N : ℕ} (C : ℝ → ℝ) (hC : Continuous C) (hper : ∀ φ, C (φ + 2 * Real.pi) = C φ)
    (R ξ : Matrix (Qb N) (Qb N) ℂ) :
    avgCost C R ξ =
      (1 / (2 * Real.pi)) * ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        C (-φ') * (Matrix.trace (R * phaseShift N φ' * ξ * (phaseShift N φ')ᴴ)).re := by sorry

end QubitPhaseEst

