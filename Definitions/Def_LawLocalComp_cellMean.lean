import Mathlib
import Definitions.Def_LawLocalComp_Law

namespace LawLocalComp

/-- **The conditional mean of a cell.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), §3, p.5 ("Each label retains its mass and conditional mean"); Lemma 7.2, p.13 ("Replace the full
value b + R by its cell mean").

For a cell labelling `key : ℝ → ℤ`, `cellMean X key k = E[X | key X = k]`. -/
noncomputable def cellMean (X : Law) (key : ℝ → ℤ) (k : ℤ) : ℝ :=
  (∑ x ∈ X.w.support with key x = k, x * X.w x) / ∑ x ∈ X.w.support with key x = k, X.w x

end LawLocalComp
