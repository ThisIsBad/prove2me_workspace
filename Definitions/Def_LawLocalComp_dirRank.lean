import Mathlib

namespace LawLocalComp

/-- **The direction rank `dim span{a_j}`.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), §1, p.2 ("a rank promise permits every finite selection with dim span{aj} ≤ q"). -/
noncomputable def dirRank {d n : ℕ} (a : Fin n → Fin d → ℝ) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range a))

end LawLocalComp
