import Mathlib
import Definitions.Def_HTInsensBW_PhaseType_Model
import Definitions.Def_HTInsensBW_PhaseType_InnerProduct

namespace HTInsensBW.PhaseType

open Matrix MeasureTheory

/-- **Lemma 5, p. 27.** (Wang, Maguluri, Srikant, Ying, Heavy-traffic insensitive bounds for weighted proportionally fair bandwidth sharing policies, arXiv:1808.02120v2, p. 27, Lemma 5.)
For each route `r`, `(1/κ_r) (ρ^(0)_r)ᵀ M_r (-S_rᵀ) = 1ᵀ_{K_r×1}`, where `ρ^(0)_r` is the
phase-load vector (62) and the right side is the all-ones row vector.

**Formalization Note** Hypotheses `κ_r > 0`, `λ^(0)_r > 0` (standing, pp. 5, 7). The row vector is
`v ᵥ* A`. -/
theorem lemma_5 {L R : ℕ} (N : BWNetwork L R)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r) :
    ∀ r, (1 / N.κ r) • (phaseLoad (N.D r) (N.lam0 r) ᵥ* (Mr N r * (-subgen (N.D r))ᵀ)) =
      fun _ => (1 : ℝ) := by sorry

end HTInsensBW.PhaseType

