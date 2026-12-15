import Mathlib
import Definitions.Def_ZOGlobalLB_Admissible
import Definitions.Def_ZOGlobalLB_Supplement_transcriptPrefix

namespace ZOGlobalLB

namespace Supplement

/-- The round-`i` conditional score in Xia--Yuan, arXiv:2610.19652,
Theorem A.4, p.34: `(Y_i - m_i(v)) / s_i²` times the gradient of the conditional mean,
and zero on a parameter-independent deterministic branch.

**Formalization Note.** The parameter is represented in a Euclidean coordinate chart `E p`;
the theorem is local in the candidate parameter and its score, so this is the tangent-coordinate
form of the paper's smooth-manifold notation. Histories are held fixed by applying `gradient` only
to the candidate-parameter argument. -/
noncomputable def adaptiveScore {n p : ℕ} {Ω : Type*} (v : E p)
    (branch : (i : Fin n) → (Fin i.val → ℝ) → Bool)
    (variance : (i : Fin n) → (Fin i.val → ℝ) → ℝ)
    (mean : (i : Fin n) → (Fin i.val → ℝ) → E p → ℝ)
    (Y : Ω → Fin n → ℝ) (i : Fin n) (ω : Ω) : E p :=
  if branch i (transcriptPrefix Y i ω) then
    ((Y ω i - mean i (transcriptPrefix Y i ω) v) /
        variance i (transcriptPrefix Y i ω)) •
      gradient (mean i (transcriptPrefix Y i ω)) v
  else 0

end Supplement

end ZOGlobalLB
