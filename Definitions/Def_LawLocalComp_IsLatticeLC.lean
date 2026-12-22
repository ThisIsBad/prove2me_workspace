import Mathlib
import Definitions.Def_LawLocalComp_IsLatticeRep
import Definitions.Def_LawLocalComp_IsLCSeq

namespace LawLocalComp

/-- **Lattice-log-concave laws.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), §1, p.2 ("Our structured lattice laws are X = b + ∆K … satisfying p_i² ≥ p_{i−1}p_{i+1}; point
masses are included. Offsets and spacings may vary between options").

`IsLatticeLC X`: `X = b + ΔK` for rational `b ≥ 0`, `Δ > 0` and positive rational log-concave masses on
`0, …, h`. Point masses are the case `h = 0`. Such laws are rational. -/
def IsLatticeLC (X : Law) : Prop :=
  ∃ (b Δ : ℚ) (h : ℕ) (p : ℕ → ℚ), IsLatticeRep X b Δ h p ∧ IsLCSeq h p

end LawLocalComp
