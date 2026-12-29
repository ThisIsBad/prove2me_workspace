import Mathlib

namespace ZeroSumFreeSubsetSums

/-- The translation boundary `λ_B(x) = |(B + x) \ B|` of `B ⊆ G`; Chao Liu, *A logarithmic error term for subset sums of zero-sum-free sets*, Hexagon,
hexagon:2610.00599v1,
Section 2 (p. 2). -/
noncomputable def translationBoundary {G : Type*} [AddCommGroup G] (B : Set G) (x : G) : ℕ :=
  (((fun b => b + x) '' B) \ B).ncard

end ZeroSumFreeSubsetSums
