import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P12

namespace QAlgorithms.Papers.Independent.Intakethird100.P12

open scoped ComplexConjugate ComplexOrder

/-- Theorem 2.5, PDF pp.7–8: BOTH the rank bound and full iff criterion.
Printed D ends with [I;A^t]; changed to [I;A†], required by (2.11), PDF p.6,
and the AXA† expansion, PDF p.11. Independent moderation of this correction is pending.
Here k=n is allowed, with zero-column A. -/
theorem general_extremality_criterion {d1 d2 k : ℕ}
    (rho1 : Matrix (Fin d1) (Fin d1) ℂ) (rho2 : Matrix (Fin d2) (Fin d2) ℂ)
    (hm1 : IsDensityMatrix rho1) (hm2 : IsDensityMatrix rho2)
    (rho : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ)
    (hmem : rho ∈ finiteCouplingSet rho1 rho2) (hrank : rho.rank = k) :
    (rho ∈ Set.extremePoints ℝ (finiteCouplingSet rho1 rho2) →
      (k : ℝ) ≤ Real.sqrt ((d1 : ℝ)^2 + (d2 : ℝ)^2 - 1)) ∧
    ∀ (hkn : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
      (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) (K : Matrix (Fin k) (Fin k) ℂ),
      K.PosDef → permuteMatrix p (flatMatrix rho) = rankBlockMatrix hkn K A →
      (rho ∈ Set.extremePoints ℝ (finiteCouplingSet rho1 rho2) ↔
        compressedLocalSpace hkn p A = {L | L.IsHermitian}) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P12

