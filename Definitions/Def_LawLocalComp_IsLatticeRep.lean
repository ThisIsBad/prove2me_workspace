import Mathlib
import Definitions.Def_LawLocalComp_Law

namespace LawLocalComp

/-- **A finite rational lattice law `X = b + ΔK`.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), §1, p.2 ("Our structured lattice laws are X = b + ∆K, with rational b ≥ 0, ∆ > 0 and positive
rational masses on consecutive 0, . . . , h"); §7, p.13 ("Write X = b + R = b + ∆K").

`IsLatticeRep X b Δ h p`: `b ≥ 0` and `Δ > 0` are rational, the rational masses `p 0, …, p h` are
positive and sum to `1`, and `X` puts mass `p i` on `b + iΔ`. `h = 0` is the point mass at `b`. -/
def IsLatticeRep (X : Law) (b Δ : ℚ) (h : ℕ) (p : ℕ → ℚ) : Prop :=
  0 ≤ b ∧ 0 < Δ ∧ (∀ i ≤ h, 0 < p i) ∧ ∑ i ∈ Finset.range (h + 1), p i = 1 ∧
    X.w = ∑ i ∈ Finset.range (h + 1), Finsupp.single ((b : ℝ) + i * (Δ : ℝ)) (p i : ℝ)

end LawLocalComp
