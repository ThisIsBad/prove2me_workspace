import Mathlib
import Definitions.Def_SqrtAgreement_SRA_Model

namespace SqrtAgreement.SRA

theorem expE_concentration (n : ℕ) (α K ε : ℝ) (hα : 0 < α) (hK : 0 < K) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ (k m : ℕ) (G : GenModel m k), G.Valid → G.AlphaSeparated α →
      ∀ (N M : ℕ), N0 < N → ∀ S : Setting N M, S.Valid n →
        ∀ (j : Fin M) (y : Fin k),
          |expE G K S (symm (truthful k)) j y - K / Real.sqrt (G.agree y)| ≤ ε := by sorry

end SqrtAgreement.SRA

