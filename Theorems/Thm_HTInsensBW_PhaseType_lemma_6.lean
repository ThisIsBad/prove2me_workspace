import Mathlib
import Definitions.Def_HTInsensBW_PhaseType_Model
import Definitions.Def_HTInsensBW_PhaseType_InnerProduct

namespace HTInsensBW.PhaseType

open Matrix MeasureTheory

/-- **Lemma 6, p. 27.** (Wang, Maguluri, Srikant, Ying, Heavy-traffic insensitive bounds for weighted proportionally fair bandwidth sharing policies, arXiv:1808.02120v2, p. 27, Lemma 6.)
For each route `r` there is `η_r > 0` such that
`½ M_r (-S_rᵀ) + ½ (-S_r) M_r - η_r M_r` is positive semidefinite.

**Formalization Note** Hypotheses `κ_r > 0`, `λ^(0)_r > 0` (standing). -/
theorem lemma_6 {L R : ℕ} (N : BWNetwork L R)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r) :
    ∀ r, ∃ η : ℝ, 0 < η ∧
      ((1 / 2 : ℝ) • (Mr N r * (-subgen (N.D r))ᵀ) + (1 / 2 : ℝ) • ((-subgen (N.D r)) * Mr N r)
        - η • Mr N r).PosSemidef := by sorry

end HTInsensBW.PhaseType

