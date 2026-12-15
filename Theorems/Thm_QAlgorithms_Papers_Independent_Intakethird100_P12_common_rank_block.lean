import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P12

namespace QAlgorithms.Papers.Independent.Intakethird100.P12

open scoped ComplexConjugate ComplexOrder

/-- Proposition 2.1, PDF pp.3–4: the source's 'positive definite' means PSD;
only K is strict. The SAME sigma,A precede all midpoint summands. -/
theorem common_rank_block {n k : ℕ} (rho : Matrix (Fin n) (Fin n) ℂ)
    (hpsd : rho.PosSemidef) (hrank : rho.rank = k) (hkn : k < n) :
    ∃ (p : Equiv.Perm (Fin n)) (A : Matrix (Fin k) (Fin (n-k)) ℂ)
      (K : Matrix (Fin k) (Fin k) ℂ),
      K.PosDef ∧ permuteMatrix p rho = rankBlockMatrix hkn.le K A ∧
      ∀ (rhoFirst rhoSecond : Matrix (Fin n) (Fin n) ℂ),
        rhoFirst.PosSemidef → rhoSecond.PosSemidef →
        rho = (1 / 2 : ℂ) • (rhoFirst + rhoSecond) →
        ∃ (KFirst KSecond : Matrix (Fin k) (Fin k) ℂ),
          KFirst.PosSemidef ∧ KSecond.PosSemidef ∧
          permuteMatrix p rhoFirst = rankBlockMatrix hkn.le KFirst A ∧
          permuteMatrix p rhoSecond = rankBlockMatrix hkn.le KSecond A := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P12

