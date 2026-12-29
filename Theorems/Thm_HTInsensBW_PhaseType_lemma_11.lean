import Mathlib
import Definitions.Def_HTInsensBW_PhaseType_Model
import Definitions.Def_HTInsensBW_PhaseType_InnerProduct

namespace HTInsensBW.PhaseType

open Matrix MeasureTheory

/-- **Lemma 11, p. 39 — the inner product `M` is well defined and positive definite.**
(Wang, Maguluri, Srikant, Ying, Heavy-traffic insensitive bounds for weighted proportionally fair bandwidth sharing policies, arXiv:1808.02120v2, p. 39, Lemma 11; definition (65)–(67), p. 24.)
For every route `r`, every entry integrand of `M_r` in (67) is integrable on `(0, ∞)` (so `M_r` is
well defined), and `M_r` is positive definite; consequently the block-diagonal `M` is positive
definite.

**Formalization Note** "Well-defined" is read as the proof reads it (p. 39): the entrywise integrals
converge. Without that clause a non-integrable integrand would have Bochner integral `0`. The
hypotheses `κ_r > 0`, `λ^(0)_r > 0` are the standing ones (pp. 5, 7); the class `D` structure
(distinct block rates, positive first-phase mass) is in `PhaseTypeD`. -/
theorem lemma_11 {L R : ℕ} (N : BWNetwork L R)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r) :
    (∀ r, (∀ k₁ k₂ : Phase (N.D r),
        IntegrableOn (Mintegrand (N.D r) k₁ k₂) (Set.Ioi (0 : ℝ))) ∧ (Mr N r).PosDef) ∧
      (Mfull N).PosDef := by sorry

end HTInsensBW.PhaseType

