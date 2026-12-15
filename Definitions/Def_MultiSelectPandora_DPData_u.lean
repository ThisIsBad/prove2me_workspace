import Mathlib
import Definitions.Def_MultiSelectPandora_DPData
import Definitions.Def_MultiSelectPandora_DPData_openGain
import Definitions.Def_MultiSelectPandora_DPData_claimGain
import Definitions.Def_MultiSelectPandora_DPPolicy
import Definitions.Def_MultiSelectPandora_insertTop

namespace MultiSelectPandora

/-- **The expected total reward `u(π, J)`, from the state `0`.** Beyhaghi–Han–Luqman manuscript, §3.1, p.7 (PDF p.8), and
Definition 3.23, p.15 (PDF p.16): "`u(π, J)` denotes the expected total reward of `π` on `J`".

**Formalization Note.** The horizon is `T = n`. A closed action on a box already used is invalid: the process then halts
with no further reward, which is what repeating `end` gives. This is the expected sum of the rewards, not a telescoped
expression: on `I^SL` the telescoping fails (p.15, PDF p.16). -/
noncomputable def DPData.u {n : ℕ} {s : Fin n → ℕ} (J : DPData n s) (k : ℕ) (π : DPPolicy n) : ℝ :=
  go n Finset.univ (0 : Fin k → ℝ) []
where
  /-- the recursion on the steps left, with the unused boxes, the state and the history -/
  go : ℕ → Finset (Fin n) → (Fin k → ℝ) → List (DPAct n × ℕ) → ℝ
    | 0, _, _, _ => 0
    | m + 1, U, α, h =>
      match π h with
      | .openBox i =>
        if i ∈ U then
          ∑ j : Fin (s i), J.prob i j *
            (J.openGain α i j + go m (U.erase i) (insertTop α (J.x i j)) (h ++ [(.openBox i, j.val)]))
        else 0
      | .claim i =>
        if i ∈ U then J.claimGain α i + go m (U.erase i) (insertTop α (J.b i)) (h ++ [(.claim i, 0)])
        else 0
      | .stop => go m U α (h ++ [(.stop, 0)])

end MultiSelectPandora
