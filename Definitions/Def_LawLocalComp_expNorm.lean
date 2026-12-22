import Mathlib
import Definitions.Def_LawLocalComp_Law

namespace LawLocalComp

/-- **The expected norm `E g(L)` of an independent load `L = ∑_j X_j a_j`.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), §1, p.2 ("For independent sizes Xj, fixed aj ∈ Rd + and any norm g … write L = Σj Xj aj";
"Identical laws have the same output law, sampled independently per copy").

`expNorm g X a = ∑_x (∏_j P(X_j = x_j)) · g(∑_j x_j a_j)`, the sum over all atom profiles `x`.

**Formalization Note.** Independence is the product weight. Applying a map `Φ` to every job,
`expNorm g (fun j => Φ (X j)) a` is `E g(L̃)` with independent outputs sampled per copy. -/
noncomputable def expNorm {d n : ℕ} (g : (Fin d → ℝ) → ℝ) (X : Fin n → Law)
    (a : Fin n → Fin d → ℝ) : ℝ :=
  ∑ x ∈ Fintype.piFinset (fun j => (X j).w.support), (∏ j, (X j).w (x j)) * g (∑ j, x j • a j)

end LawLocalComp
