import Definitions.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem cor3 (m : ℕ) (s : Fin m → ℝ) (hm : 2 ≤ m) (hs : ∀ i, 0 < s i) (hmono : Monotone s) :
    PoAFEq s 1 ((∑ i, s i) / s ⟨0, by omega⟩) := by
  sorry

end Zhang2026SptLpt

