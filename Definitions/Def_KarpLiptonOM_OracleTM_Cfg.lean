import Mathlib
import Definitions.Def_KarpLiptonOM_OracleTM

namespace KarpLiptonOM

/-- A configuration of an oracle machine: its state, its work tape and its query tape
(Hirsch–Volkovich, *The Ultimate Karp–Lipton Collapse*, STOC 2027 submission manuscript (sha256 aca09a2b…7c62fd1b), §A.2.2, p.21). -/
structure OracleTM.Cfg (M : OracleTM) where
  /-- the current state -/
  state : M.Q
  /-- the work tape -/
  work : Tape M.Γ
  /-- the query tape -/
  query : Tape M.Γ

end KarpLiptonOM
