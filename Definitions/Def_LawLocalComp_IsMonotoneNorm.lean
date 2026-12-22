import Mathlib

namespace LawLocalComp

/-- **A norm monotone on the nonnegative orthant.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), §1, p.2 ("any norm g monotone on Rd +"; "The norm need not be symmetric"); §2, p.3.

`IsMonotoneNorm g` for `g : ℝ^d → ℝ`: `g` is a norm (definite, absolutely homogeneous, subadditive)
and `0 ≤ x ≤ y` coordinatewise implies `g x ≤ g y`.

**Formalization Note.** The norm is a predicate on functions rather than a `Norm` instance, because
`Fin d → ℝ` already carries Mathlib's sup norm `‖·‖`; that ambient norm is the maximum norm of
(14). Nonnegativity of `g` follows from the axioms. -/
def IsMonotoneNorm {d : ℕ} (g : (Fin d → ℝ) → ℝ) : Prop :=
  (∀ x, g x = 0 → x = 0) ∧ (∀ (c : ℝ) x, g (c • x) = |c| * g x) ∧
    (∀ x y, g (x + y) ≤ g x + g y) ∧ ∀ x y, 0 ≤ x → x ≤ y → g x ≤ g y

end LawLocalComp
