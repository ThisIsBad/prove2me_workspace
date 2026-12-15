import Mathlib
import Definitions.Def_MultiSelectPandora_DPData
import Definitions.Def_MultiSelectPandora_DPData_openGain
import Definitions.Def_MultiSelectPandora_DPData_claimGain
import Definitions.Def_MultiSelectPandora_DPAct
import Definitions.Def_MultiSelectPandora_insertTop

namespace MultiSelectPandora

/-- **One execution along a fixed sequence of actions and realizations**: the final state and the total reward.
Beyhaghi–Han–Luqman manuscript, Claim 3.1, p.7 (PDF p.8), and Lemma 3.26, p.16 (PDF p.17).

**Formalization Note.** An out-of-range position is a no-op with reward `0`. The trace does not check that a box is used
once: the results about traces hold without that. -/
noncomputable def DPData.runTrace {n : ℕ} {s : Fin n → ℕ} (J : DPData n s) {k : ℕ} :
    List (DPAct n × ℕ) → (Fin k → ℝ) → (Fin k → ℝ) × ℝ
  | [], α => (α, 0)
  | (.openBox i, j) :: tr, α =>
    if hj : j < s i then
      let r := J.runTrace tr (insertTop α (J.x i ⟨j, hj⟩))
      (r.1, J.openGain α i ⟨j, hj⟩ + r.2)
    else J.runTrace tr α
  | (.claim i, _) :: tr, α =>
    let r := J.runTrace tr (insertTop α (J.b i))
    (r.1, J.claimGain α i + r.2)
  | (.stop, _) :: tr, α => J.runTrace tr α

end MultiSelectPandora
