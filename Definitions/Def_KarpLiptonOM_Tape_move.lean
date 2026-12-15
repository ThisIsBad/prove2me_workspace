import Mathlib
import Definitions.Def_CookPvsNP_defs
import Definitions.Def_KarpLiptonOM_Tape

namespace KarpLiptonOM

/-- Write `s` on the scanned square and move the head one square (the two cases of the published
Cook step `CookPvsNP.TM.step`; moving left from the leftmost square adds a blank square)
(Hirsch–Volkovich, *The Ultimate Karp–Lipton Collapse*, STOC 2027 submission manuscript (sha256 aca09a2b…7c62fd1b), §A.2.1, p.20). -/
def Tape.move {Γ : Type} (t : Tape Γ) (s : Option Γ) : CookPvsNP.Move → Tape Γ
  | .right => ⟨s :: t.left, t.right.headD none, t.right.tail⟩
  | .left =>
    match t.left with
    | [] => ⟨[], none, s :: t.right⟩
    | a :: x => ⟨x, a, s :: t.right⟩

end KarpLiptonOM
