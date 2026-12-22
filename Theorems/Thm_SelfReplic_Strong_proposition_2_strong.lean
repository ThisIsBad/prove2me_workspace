import Mathlib
import Definitions.Def_SelfReplic_Strong_Model

namespace SelfReplic.Strong

/-- Proposition 2 (first half), p. 9: under Strong Replicability `(r − ρ)π > cr + h`, every
optimal trajectory keeps the inventory positive before `T`, whatever the horizon `T`. -/
theorem proposition_2_strong (P : Params) (hP : P.Standing) (hSR : P.StrongRepl)
    (x : Traj) (hx : IsOptimal P x) :
    ∀ t ∈ Set.Ico 0 P.T, 0 < x.I t := by sorry

end SelfReplic.Strong

