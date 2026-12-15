import Mathlib
import Definitions.Def_MultiSelectPandora_Inst

namespace MultiSelectPandora

/-- **Validity of an instance.** Beyhaghi–Han–Luqman manuscript, §2.1, p.5 (PDF p.6): `c_i ≥ 0`, `v_i ≥ 0`, and each
`F_i` a probability law.

**Formalization Note.** A zero cost, zero values, `n = 0` and `k > n` are all allowed, as on the page; there is no
distinct-values condition. `∑ prob = 1` excludes an empty support. -/
def Inst.Valid (I : Inst) : Prop :=
  (∀ i, 0 ≤ I.c i) ∧ (∀ i j, 0 ≤ I.val i j) ∧ (∀ i j, 0 ≤ I.prob i j) ∧ ∀ i, ∑ j, I.prob i j = 1

end MultiSelectPandora
