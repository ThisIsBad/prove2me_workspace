import Mathlib
import Definitions.Def_KarpLiptonOM_OracleTM_run
import Definitions.Def_KarpLiptonOM_OracleTM_init

namespace KarpLiptonOM

/-- The machine with oracle `O` halts on input `w` within `t` steps (Hirsch–Volkovich, *The Ultimate Karp–Lipton Collapse*, STOC 2027 submission manuscript (sha256 aca09a2b…7c62fd1b), §A.2.1, p.20). -/
def OracleTM.HaltsWithin (M : OracleTM) (O : Set (List Bool)) (t : ℕ) (w : List (Option Bool)) :
    Prop :=
  (M.run O t (M.init w)).state = M.qaccept ∨ (M.run O t (M.init w)).state = M.qreject

end KarpLiptonOM
