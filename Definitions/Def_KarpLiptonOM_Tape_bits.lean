import Mathlib
import Definitions.Def_KarpLiptonOM_Tape

namespace KarpLiptonOM

/-- The binary string written on a tape from the scanned square rightwards: the maximal run of
squares holding `ι(0)` or `ι(1)`, read as bits (Hirsch–Volkovich, *The Ultimate Karp–Lipton Collapse*, STOC 2027 submission manuscript (sha256 aca09a2b…7c62fd1b), §A.2.1, p.20).

**Formalization Note** This is how an oracle machine's query string (on the query tape) and its
output string (on the work tape) are read: the run stops at the first blank or non-bit symbol. -/
def Tape.bits {Γ : Type} [DecidableEq Γ] (ι : Option Bool ↪ Γ) (t : Tape Γ) : List Bool :=
  ((t.head :: t.right).takeWhile
      (fun s => decide (s = some (ι (some true)) ∨ s = some (ι (some false))))).map
    (fun s => decide (s = some (ι (some true))))

end KarpLiptonOM
