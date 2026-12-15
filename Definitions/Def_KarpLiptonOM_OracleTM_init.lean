import Mathlib
import Definitions.Def_KarpLiptonOM_OracleTM_Cfg

namespace KarpLiptonOM

/-- The initial configuration on input `w ∈ {0, 1, #}*`: initial state, `w` on the work tape with
the head on its first symbol, empty query tape (Hirsch–Volkovich, *The Ultimate Karp–Lipton Collapse*, STOC 2027 submission manuscript (sha256 aca09a2b…7c62fd1b), §A.2.1, p.20). -/
def OracleTM.init (M : OracleTM) (w : List (Option Bool)) : M.Cfg where
  state := M.q₀
  work := ⟨[], (w.map (fun s => some (M.ι s))).headD none, (w.map (fun s => some (M.ι s))).tail⟩
  query := ⟨[], none, []⟩

end KarpLiptonOM
