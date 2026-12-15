import Mathlib
import Definitions.Def_CookPvsNP_defs

namespace KarpLiptonOM

/-- A tape of a Turing machine, in the style of the published Cook model (`CookPvsNP.Cfg`): the
squares left of the head (nearest first), the scanned square, and the squares to its right; `none`
is the blank. Used for the work tape and the query tape of oracle machines
(Hirsch–Volkovich, *The Ultimate Karp–Lipton Collapse*, STOC 2027 submission manuscript (sha256 aca09a2b…7c62fd1b), §A.2.1, p.20: "oracle machines are deterministic"). -/
structure Tape (Γ : Type) where
  /-- squares to the left of the head, nearest first -/
  left : List (Option Γ)
  /-- the scanned square -/
  head : Option Γ
  /-- squares to the right of the head -/
  right : List (Option Γ)

end KarpLiptonOM
