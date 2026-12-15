import Mathlib

namespace ZOGlobalLB

namespace Supplement

/-- The realized response history strictly before round `i` of a finite transcript.
This is the zero-based Lean encoding of `T_{i-1}` in Xia--Yuan,
arXiv:2610.19652, Theorem A.4, pp.34--35. -/
def transcriptPrefix {n : ℕ} {Ω : Type*} (Y : Ω → Fin n → ℝ) (i : Fin n) (ω : Ω) :
    Fin i.val → ℝ :=
  fun j => Y ω ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩

end Supplement

end ZOGlobalLB
