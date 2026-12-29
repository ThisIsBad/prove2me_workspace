import Mathlib

namespace ZeroSumFreeSubsetSums

/-!
# Antisymmetric sets, `C* = C ∪ (-C) ∪ {0}`, sumsets `rX`, and `τ_m`

Chao Liu, *A logarithmic error term for subset sums of zero-sum-free sets*, Hexagon,
hexagon:2610.00599v1, Section 2 (p. 2).
-/

open scoped Pointwise

/-- `C` is antisymmetric if `C ∩ (-C) = ∅` (p. 2). In particular `C` contains neither `0` nor an
element of order two. -/
def Antisymmetric {G : Type*} [AddCommGroup G] (C : Set G) : Prop :=
  C ∩ (-C) = ∅

/-- `C* = C ∪ (-C) ∪ {0}` (p. 2). -/
def symmetrization {G : Type*} [AddCommGroup G] (C : Set G) : Set G :=
  C ∪ (-C) ∪ {0}

/-- The sumset `rX = X + ⋯ + X` with exactly `r` summands, repetitions allowed (p. 2).

**Formalization Note.** This is written out explicitly because `r • X` in Mathlib can also denote
the dilate `{r • x : x ∈ X}`. -/
def iterSumset {G : Type*} [AddCommGroup G] (r : ℕ) (X : Set G) : Set G :=
  {y | ∃ x : Fin r → G, (∀ i, x i ∈ X) ∧ ∑ i, x i = y}

/-- The triangular number `τ_m = m(m+1)/2` (p. 2). The division is exact. -/
def tau (m : ℕ) : ℕ :=
  m * (m + 1) / 2

end ZeroSumFreeSubsetSums
