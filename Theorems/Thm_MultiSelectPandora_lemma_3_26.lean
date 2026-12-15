import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_Inst_Valid
import Definitions.Def_MultiSelectPandora_OPT
import Definitions.Def_MultiSelectPandora_stFloor
import Definitions.Def_MultiSelectPandora_theta
import Definitions.Def_MultiSelectPandora_DL
import Definitions.Def_MultiSelectPandora_IS
import Definitions.Def_MultiSelectPandora_ISL
import Definitions.Def_MultiSelectPandora_DPData_runTrace
import Definitions.Def_MultiSelectPandora_DPAct

namespace MultiSelectPandora

/-- **Lemma 3.26 (mixed phase)**, p.16 (PDF p.17); proof p.33 (PDF p.34). Beyhaghi–Han–Luqman manuscript.

Run `I^S` and `I^SL` with the same actions and realizations. As long as `α_t` is not fully large, neither is `α^SL_t`, the two have the same floor, and the two marginal rewards agree. They become fully large at the same step `t*`, and `α^SL_{t*}` is the entrywise `D^L`-rounding of `α_{t*}`.

**Formalization Note.** Fix a trace and a step `t` such that the states before `t` are not fully large. Then `α^SL_t` is the entrywise `D^L`-rounding of `α_t` (the proof's induction, and at `t*` the last clause of the page). The two are fully large together. If they are not, the floors agree and so does the reward of step `t`. `ε < 1` is what makes `b_i` small (p.14). `0 < OPT` excludes `θ = 0`. -/
theorem lemma_3_26 (I : Inst) (hI : I.Valid) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hOPT : 0 < OPT I k) (tr : List (DPAct I.n × ℕ)) (t : ℕ) (ht : t ≤ tr.length)
    (hbefore : ∀ t' < t, stFloor ((IS I k ε).runTrace (tr.take t') (0 : Fin k → ℝ)).1 < theta I k ε) :
    (∀ j, ((ISL I k ε).runTrace (tr.take t) (0 : Fin k → ℝ)).1 j =
      DL I k ε (((IS I k ε).runTrace (tr.take t) (0 : Fin k → ℝ)).1 j)) ∧
    (theta I k ε ≤ stFloor ((IS I k ε).runTrace (tr.take t) (0 : Fin k → ℝ)).1 ↔
      theta I k ε ≤ stFloor ((ISL I k ε).runTrace (tr.take t) (0 : Fin k → ℝ)).1) ∧
    (stFloor ((IS I k ε).runTrace (tr.take t) (0 : Fin k → ℝ)).1 < theta I k ε →
      stFloor ((ISL I k ε).runTrace (tr.take t) (0 : Fin k → ℝ)).1 =
        stFloor ((IS I k ε).runTrace (tr.take t) (0 : Fin k → ℝ)).1 ∧
      ((IS I k ε).runTrace ((tr.drop t).take 1)
          ((IS I k ε).runTrace (tr.take t) (0 : Fin k → ℝ)).1).2 =
        ((ISL I k ε).runTrace ((tr.drop t).take 1)
          ((ISL I k ε).runTrace (tr.take t) (0 : Fin k → ℝ)).1).2) := by sorry

end MultiSelectPandora

