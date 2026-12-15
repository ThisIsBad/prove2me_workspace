import Definitions.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem lemma_3_8 (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (T : Fin 2 → Matrix (Fin n) (Fin n) F) (d r : ℕ) :
    (numWitnesses F T d r : ℝ) ≤ numSubreps F T d (d + r) ∧
      (numSubreps F T d (d + r) : ℝ) - numWitnesses F T d r ≤
        Cq (Fintype.card F) * (Fintype.card F : ℝ) ^ d * numSubreps F T (d + 1) (d + r) := by
  sorry

end JezernikReineke2026

