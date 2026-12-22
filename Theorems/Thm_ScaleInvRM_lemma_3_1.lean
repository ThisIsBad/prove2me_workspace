import Mathlib
import Definitions.Def_ScaleInvRM_RegretMatching

namespace ScaleInvRM

/-- Lemma 3.1 (Zhang, Anagnostides and Sandholm, arXiv:2510.04407v3, Lemma 3.1, p. 6 (PDF 8)).
For RM and RM+ (Algorithm 1), `‖[r(t+1)]₊‖₂ ≥ ‖[r(t)]₊‖₂` at every round `t ≥ 1`, for every utility
sequence and every admissible choice of the arbitrary strategies.

**Formalization Note.** `plus = true` is RM+, `plus = false` is RM; `ι` is a nonempty finite action
set (`n ≥ 1`). -/
theorem lemma_3_1 {ι : Type} [Fintype ι] [Nonempty ι] (plus : Bool) (u r x : ℕ → ι → ℝ)
    (h : IsRMRun plus u r x) (t : ℕ) (ht : 1 ≤ t) :
    l2 (posPart (r t)) ≤ l2 (posPart (r (t + 1))) := by sorry

end ScaleInvRM

