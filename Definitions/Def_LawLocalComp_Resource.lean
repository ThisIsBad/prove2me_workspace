import Mathlib

namespace LawLocalComp

/-- **The supplied resources.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), §1, p.2 ("A horizon bounds selection size by N; a rank promise permits every finite
selection with dim span{aj} ≤ q"; "according to the supplied resources. With both …").

A resource is a horizon `N`, a rank promise `q`, or both. -/
inductive Resource where
  | horizon (N : ℕ)
  | rank (q : ℕ)
  | both (N q : ℕ)
  deriving DecidableEq

end LawLocalComp
