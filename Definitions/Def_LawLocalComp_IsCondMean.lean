import Mathlib
import Definitions.Def_LawLocalComp_Law
open Classical

namespace LawLocalComp

/-- **`Y` is a conditional-mean replacement of `X`.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), §1, p.2 ("Our contracting maps use actual conditional means"); §6, p.9 ("Here Y = E[X | Λ];
labels may be unordered and randomly split"); §3, p.5 ("split boundary atoms rationally").

`IsCondMean X Y` holds when there is a coupling `π` of `X` and `Y` (a finitely supported joint law
on `ℝ × ℝ` with first marginal `X` and second marginal `Y`) under which `E[X | Y] = Y`: for every
output value `y`, `∑_x x · π(x, y) = y · P(Y = y)`.

**Formalization Note.** `E[X | Y] = Y` under some coupling is equivalent to `Y = E[X | Λ]` for a
randomized label `Λ` (take `Λ = Y`), which is the paper's reading: labels may split atoms at random.
It is not `Y = E[X | σ(f(X))]` for a deterministic labelling `f`. -/
def IsCondMean (X Y : Law) : Prop :=
  ∃ π : ℝ × ℝ →₀ ℝ, (∀ z, 0 ≤ π z) ∧
    (∀ x : ℝ, ∑ z ∈ π.support with z.1 = x, π z = X.w x) ∧
    (∀ y : ℝ, ∑ z ∈ π.support with z.2 = y, π z = Y.w y) ∧
    (∀ y : ℝ, ∑ z ∈ π.support with z.2 = y, z.1 * π z = y * Y.w y)

end LawLocalComp
