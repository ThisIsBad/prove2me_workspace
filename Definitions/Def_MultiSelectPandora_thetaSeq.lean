import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_OPThat
import Definitions.Def_MultiSelectPandora_phi
import Definitions.Def_MultiSelectPandora_theta

namespace MultiSelectPandora

/-- **The points `θ_1, θ_2, …` of the large-value grid, before its last point.** Beyhaghi–Han–Luqman manuscript, Definition 3.21
with footnote 1, p.15 (PDF p.16): `θ_1 := θ` and, as long as `φ(θ_l) > ε OPT^`, `θ_{l+1}` is the unique `x > θ_l` with
`φ(x) = φ(θ_l) − ε OPT^`.

**Formalization Note.** The body writes `ε OPT` "for clarity"; footnote 1 says the algorithm uses `ε OPT^`, since `OPT` is not
known. The grid here is the footnote's. The solution is unique, so the `sInf` of the solution set is that solution. Once the
loop's condition fails the sequence stays constant, so it is a sequence on all of `ℕ`. -/
noncomputable def thetaSeq (I : Inst) (k : ℕ) (ε : ℝ) : ℕ → ℝ
  | 0 => theta I k ε
  | l + 1 =>
    if ε * OPThat I k < phi I (thetaSeq I k ε l) then
      sInf {x : ℝ | thetaSeq I k ε l < x ∧ phi I x = phi I (thetaSeq I k ε l) - ε * OPThat I k}
    else thetaSeq I k ε l

end MultiSelectPandora
