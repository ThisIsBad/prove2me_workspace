import Mathlib
import Definitions.Def_ReLUSynth_Boolean_Calibrated

namespace ReLUSynth.Boolean

/-- Lemma 4.8 (p. 23): the calibrated target `f` is monotone, every coordinate is essential,
`f(0) = f(e_j) = 0` for every coordinate `j`, the nonminimal winning vertices (winners from which
deleting some selected coordinate still wins) affinely span `ℝ^d`, and `f` has a pairwise mixed
difference of `−1` on a Boolean face. -/
theorem lemma_4_8 (c : CalibData) (hc : c.Valid) :
    Monotone c.target ∧
    (∀ t : Coord c, ∃ x : Coord c → Bool,
      c.target (Function.update x t false) ≠ c.target (Function.update x t true)) ∧
    c.target (fun _ => false) = false ∧
    (∀ t : Coord c, c.target (fun s => decide (s = t)) = false) ∧
    affineSpan ℝ {v : Coord c → ℝ | ∃ x : Coord c → Bool, v = boolVec x ∧ c.target x = true ∧
      ∃ t, x t = true ∧ c.target (Function.update x t false) = true} = ⊤ ∧
    ∃ (s t : Coord c) (x : Coord c → Bool), s ≠ t ∧
      mixedDiff (fun y => bitR (c.target y)) s t x = -1 := by sorry

end ReLUSynth.Boolean

