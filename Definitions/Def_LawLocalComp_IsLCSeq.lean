import Mathlib

namespace LawLocalComp

/-- **A log-concave mass sequence.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), §1, p.2 ("positive rational masses on consecutive 0, . . . , h satisfying p_i² ≥ p_{i−1}p_{i+1}").

`IsLCSeq h p`: `p (i−1) p (i+1) ≤ p i ^ 2` for `0 < i < h`. -/
def IsLCSeq (h : ℕ) (p : ℕ → ℚ) : Prop :=
  ∀ i : ℕ, 0 < i → i < h → p (i - 1) * p (i + 1) ≤ p i ^ 2

end LawLocalComp
