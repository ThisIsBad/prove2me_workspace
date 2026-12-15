import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_MaxV

namespace MultiSelectPandora

/-- **The level `⊤`, as a real number.** Beyhaghi–Han–Luqman manuscript, Definition 3.21 with footnote 2, p.15 (PDF p.16), and
Remark A.4, p.31 (PDF p.32).

**Formalization Note.** Here `⊤ = max{MaxV, largest value of the instance} + 1`. Footnote 2 reads `⊤` as "an arbitrary fixed
number greater than `MaxV`; nothing depends on the choice", but Remark A.4 needs "`D^L(v) ≥ v` … for every `v`" and "every action
has `g ≤ 0`" when `⊤` is the floor, and Claim A.7 needs the same. These hold only if `⊤` is at least every value. With
`⊤ = MaxV + 1`, Claim 3.30 fails: two boxes, each `1000` with probability `0.1` and else `0`, `c = 90`, `k = 1`, `ε = 1/4`, give
`θ = 476` and `⊤ = 477`, and opening both boxes has reward larger on `I^SL` than on `I` by `5.23`. -/
noncomputable def topLevel (I : Inst) (k : ℕ) (ε : ℝ) : ℝ :=
  Finset.univ.fold max (MaxV I k ε) (fun i => Finset.univ.fold max 0 (I.val i)) + 1

end MultiSelectPandora
