import Mathlib
import Definitions.Def_KarpLiptonOM_OracleTM_step

namespace KarpLiptonOM

/-- The configuration reached after `t` steps with oracle `O` (Hirsch–Volkovich, *The Ultimate Karp–Lipton Collapse*, STOC 2027 submission manuscript (sha256 aca09a2b…7c62fd1b), §A.2.2, p.21). -/
noncomputable def OracleTM.run (M : OracleTM) (O : Set (List Bool)) (t : ℕ) (c : M.Cfg) : M.Cfg :=
  (M.step O)^[t] c

end KarpLiptonOM
